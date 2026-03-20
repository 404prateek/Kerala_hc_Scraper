# -*- coding: utf-8 -*-
"""
Kerala High Court Cause List Scraper
======================================
Fixed bugs (cumulative):

  BUG 1 — Header pollution on new-list-type pages
    Pages like page 23 have the full IN THE HIGH COURT header (top ~129-285).
    With skip_top=40 every header word polluted the body parser.
    FIX: _find_header_bottom() checks every page for Sr.No.; if found,
    skip_top = Sr.No.top + 20 for that page.

  BUG 2 — Column layout varies across PDF pages
    Layout A (most pages): adv_x=369.2  → party_right=359.2
    Layout B (some pages): adv_x=353.9  → party_right=343.9
    Using Layout A col_fn on a Layout B page puts advocate names (x=353.9)
    into the party column → they land in the respondent field.
    FIX: _detect_column_boundaries() is called on EVERY full-header page,
    not just page 0. Each page uses its own col_fn.

  BUG 3 — Dash separator (———) discarded on Filing Mode / ONLINE / IN / WITH rows
    The handlers had `if adv and not re.match(dash_pattern, adv): append(adv)`
    The `not` skipped the separator → split never happened.
    FIX: All row handlers unconditionally do `if adv: adv_row_tokens.append(adv)`.

  BUG 4 — WITH / IN rows were in _RE_FILING, suppressing their adv tokens
    FIX: WITH/IN have their own handler that always appends adv.

  BUG 5 — case_right midpoint too tight (year tokens leaked into party col)
    FIX: case_right = party_x - 10.

  BUG 6 — causeListType included trailing " CAUSELIST" word
    FIX: _strip_causelist_suffix() removes it.

  BUG 7 — hearingDate captured section headings containing weekday names
    e.g. "FRIDAY - MATTERS RELATED TO BUILDING LEASE..." matched the weekday
    regex even though it's a section heading with no date.
    FIX: only accept a line as hearingDate if it also contains a 4-digit year.

  BUG 8 — "OFFLINE-IA-1/2025-TIME EXTENSION" not recognised as filing mode
    These lines start with ONLINE-/OFFLINE- and contain an IA reference.
    FIX: _RE_FILING_INLINE matches "ONLINE-..." / "OFFLINE-..." and extracts
    the filing mode prefix, treating the rest as a connected-matter token.

  BUG 9 — hearingDate Samvat calendar suffix not stripped
    FIX: _clean_hearing_date() strips "/ 21st Phalguna, 1947" portion.

  BUG 10 — "Vs" skipped in ONLINE / Filing Mode row handlers → respondent merges into petitioner
    When "Vs" appeared in the party column on an ONLINE or Filing Mode row,
    the handlers explicitly filtered it out with `not re.match(Vs, pt)`.
    This meant _vs_seen was never set → all subsequent party text (the respondent
    name) kept flowing into the petitioner field instead.
    FIX: Remove the "not Vs" guard. Call _route_party(open_case, pt) for every pt
    value on every row type. _route_party already handles "Vs" correctly —
    it sets _vs_seen=True and adds nothing to either field.

  BUG 11 — _RE_SECTION used .search() instead of .match() with full-string anchor
    Because the regex used .search(), any row whose case-column text merely
    CONTAINED a section keyword triggered a section reset. Two consequences:
    (a) Remark continuation rows like "PETITIONER AND WRITTEN SUBMISSION..."
        matched PETITION inside "PETITIONER", resetting in_remark=False →
        all remaining remark text fell into _cn_raw → remark leaked into caseInfo.
    (b) Section names were set to garbage values: "PETITIONER", "DAILY LIST",
        "PETITION/EARLY", etc. from partial matches in non-section rows.
    FIX: Add $ anchor to _RE_SECTION so it only matches the complete string.
    Also add `and not in_remark` guard so section detection never fires while
    we are inside a remark block — no remark continuation can ever reset the
    current section or turn off in_remark.
"""

import os, re, sys, json, time, logging, requests, pdfplumber
from bs4 import BeautifulSoup
from datetime import datetime
from urllib.parse import urljoin

BASE_URL     = "https://hckinfo.keralacourts.in/digicourt/"
LIST_URL     = BASE_URL + "index.php/Casedetailssearch/clistbyDate"
DOWNLOAD_DIR = "kerala_downloads"

HEADERS = {
    "User-Agent":      "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/122.0.0.0 Safari/537.36",
    "Accept":          "text/html,application/xhtml+xml,*/*;q=0.9",
    "Accept-Language": "en-US,en;q=0.9",
}

ROW_TOLERANCE = 4

logging.basicConfig(level=logging.INFO,
                    format="%(asctime)s  %(levelname)-8s  %(message)s",
                    datefmt="%H:%M:%S")
log = logging.getLogger("kerala_hc")

# ── Patterns ───────────────────────────────────────────────────────────────────

_RE_FOOTER = re.compile(
    r"As\s+per\s+High\s+Court|DI-1/|typewritten|A4\s+size|GSM|Page\s+set|X={5}",
    re.I)
_RE_HEADER = re.compile(
    r"IN\s+THE\s+HIGH\s+COURT|HON.?BLE|COURT\s+NO\.|Sr\.No\.|Case\s+Number|CAUSELIST",
    re.I)
# BUG 11 FIX: $ anchor added — must match the FULL cn string, not just a substring.
# Previously .search() on "PETITIONER AND WRITTEN SUBMISSION..." matched "PETITION"
# inside "PETITIONER", resetting in_remark=False and leaking remark text into caseInfo.
_RE_SECTION = re.compile(
    r"^(ADMISSION|FOR\s+HEARING|HEARING|TO\s+BE\s+SPOKEN\s+TO|FOR\s+DIRECTION"
    r"|CONNECTED\s+MATTERS|PART\s+HEARD|PART[\s\-]TWO|SEPARATE\s+LIST"
    r"|FOR\s+PRONOUNCEMENT|ORDERS\s+RESERVED"
    r"|PETITIONS?|FOR\s+DISPOSAL|FOR\s+JUDGEMENT|FOR\s+APPEARANCE"
    r"|CONDONATION\s+OF\s+FILING\s+DELAY|DELAY\s+CONDONATION"
    r"|HABEAS\s+CORPUS|DEVASWOM\s+BOARD|SABARIMALA"
    r"|EXTENSION\s+OF\s+STAY|ADJOURNED\s+MATTER"
    r"|ANTICIPATORY\s+BAIL|MEDIATION|BAIL\s+APPLICATION"
    r"|CRIMINAL\s+CASES|APPEAL\s+CASES|MISCELLANEOUS"
    r"|CHAMBER\s+LIST|URGENT\s+PETITION)$", re.I)

_RE_SRNO         = re.compile(r"^(\d{1,4}(?:\.\d+)?)$")
_RE_REMARK       = re.compile(r"^Remark\s*:\s*(.*)", re.I)
_RE_FILING_MODE  = re.compile(r"^Filing\s+Mode\s*:", re.I)
_RE_ONLINE       = re.compile(r"^(ONLINE|OFFLINE)$", re.I)
_RE_WITH_IN      = re.compile(r"^(WITH|IN)$", re.I)
# BUG 8 FIX: "OFFLINE-IA-1/2025-TIME EXTENSION" style
_RE_FILING_INLINE = re.compile(r"^(ONLINE|OFFLINE)-", re.I)

_RE_ADV_ROLE  = re.compile(
    r"^(REVIEW\s+)?(PETITIONER|APPELLANT|APPLICANT|RESPONDENT)\s*:\s*$", re.I)
_RE_DASH_SEP  = re.compile(r"^[—\u2014\-\u2500=]{5,}$")
_RE_IA        = re.compile(
    r"((?:IA|CM\.Appl|WMP|CMP|EA|OA|MA|SA|RP)\s*(?:No\.?)?\s*[\d/]+(?:/\d+)?"
    r"(?:\s*\([^)]{3,80}\))?)", re.I)

_WORD_BREAKS = [
    ("SURREND ER","SURRENDER"),("DELET ION","DELETION"),("SUBSTITUT ION","SUBSTITUTION"),
    ("T RANSPOSITION","TRANSPOSITION"),("TRANSPOSIT ION","TRANSPOSITION"),
    ("REMOV ING","REMOVING"),("CONDONAT ION","CONDONATION"),
    ("APPLICAT ION","APPLICATION"),("EXECUT ION","EXECUTION"),
    ("DIRECT ION","DIRECTION"),("RESTRICT ION","RESTRICTION"),
    ("EXCEPT ION","EXCEPTION"),("CORRECT ION","CORRECTION"),
    ("VERIFICAT ION","VERIFICATION"),("MODIF ICATION","MODIFICATION"),
    ("COMMUNICAT ION","COMMUNICATION"),("CONSIDER ATION","CONSIDERATION"),
    ("REPRESENTAT ION","REPRESENTATION"),("IMPLEMENTAT ION","IMPLEMENTATION"),
    ("CLARIFICAT ION","CLARIFICATION"),("MODIFICAT ION","MODIFICATION"),
    ("IMPLEADMENT/DELET ION","IMPLEADMENT/DELETION"),
]

_DEFAULT_SRNO_RIGHT  =  85
_DEFAULT_CASE_RIGHT  = 220
_DEFAULT_PARTY_RIGHT = 345


# ── Utilities ──────────────────────────────────────────────────────────────────

def _clean(t):
    return re.sub(r"\s+", " ", str(t)).strip()

def _fix_word_breaks(t):
    for b, f in _WORD_BREAKS:
        t = t.replace(b, f)
    t = re.sub(r"([A-Z]{3,}) ([A-Z]{2,4})\)",
               lambda m: m.group(1)+m.group(2)+")", t)
    return t

def _fix_parties(p):
    p = re.sub(r",\s*Vs\s*", " Vs ", p)
    p = re.sub(r"\s*,\s*$", "", p)
    p = re.sub(r"^\s*,\s*", "", p)
    return re.sub(r"\s{2,}", " ", p).strip()

def _clean_section(s):
    return re.sub(r"[,\s]+$", "", s).strip()

def _strip_causelist_suffix(s):
    return re.sub(r"\s+CAUSELIST\s*$", "", s, flags=re.I).strip()

def _clean_hearing_date(s):
    # Strip Samvat calendar: "/ 21st Phalguna, 1947"
    s = re.sub(r"\s*/\s*\d+\w*\s+\w+,?\s*\d{4}", "", s)
    s = re.sub(r"\s+,", ",", s)
    s = re.sub(r",\s+", ", ", s)
    return _clean(s)


# ── Column detection ───────────────────────────────────────────────────────────

def _detect_column_boundaries(words):
    """
    Detect column boundaries from the table header row on this specific page.
    BUG 2 FIX: called per page so Layout B pages (adv_x=353.9) get correct
    boundaries, not the Layout A boundaries from page 0.
    BUG 5 FIX: case_right = party_x - 10 to keep year tokens in case col.
    Returns (srno_right, case_right, party_right) or defaults if not found.
    """
    srno_x = case_x = party_x = adv_x = None
    for w in words:
        t, x = w["text"], w["x0"]
        if   t == "Sr.No."                               and srno_x  is None: srno_x  = x
        elif t == "Case"                                  and case_x  is None: case_x  = x
        elif t == "Main"                                  and party_x is None: party_x = x
        elif t in ("Petitioner/Respondent", "Advocate's") and adv_x   is None: adv_x   = x
    if srno_x is not None and case_x is not None and party_x is not None:
        return (
            (srno_x + case_x) / 2,
            party_x - 10,                           # BUG 5 FIX
            adv_x if adv_x is not None else party_x + 40,
        )
    return _DEFAULT_SRNO_RIGHT, _DEFAULT_CASE_RIGHT, _DEFAULT_PARTY_RIGHT


def _make_col_fn(srno_right, case_right, party_right):
    def _col(x0):
        if x0 < srno_right:  return "srno"
        if x0 < case_right:  return "case"
        if x0 < party_right: return "party"
        return "adv"
    return _col


def _find_header_bottom(words):
    """
    BUG 1 FIX: detect per-page body start.
    Returns y just below the Sr.No. row, or None if no full header on this page.
    """
    for w in words:
        if w["text"] == "Sr.No.":
            return w["top"] + 20
    return None


# ── Advocate column splitting ──────────────────────────────────────────────────

def _split_adv_column(adv_tokens):
    """Split at ——— separator: before → petitionerAdvocates, after → additionalParties."""
    pet, addl, past_dash = [], [], False
    for token in adv_tokens:
        token = token.strip()
        if not token: continue
        if _RE_DASH_SEP.match(token) or token.startswith("———"):
            past_dash = True; continue
        if _RE_ADV_ROLE.match(token): continue
        (addl if past_dash else pet).append(token)
    return " ".join(pet), " ".join(addl)


# ── PDF header extraction ──────────────────────────────────────────────────────

def _extract_header_info(words, header_bottom):
    rows = {}
    for w in words:
        if w["top"] >= header_bottom: continue
        b = round(w["top"] / 2) * 2
        rows.setdefault(b, []).append(w)
    lines = [_clean(" ".join(w["text"] for w in sorted(rows[b], key=lambda x: x["x0"])))
             for b in sorted(rows)]
    judges, causelist_type, hearing_date = [], "", ""
    for line in lines:
        # BUG 7 FIX: only treat as hearing date if line contains a 4-digit year
        # (prevents section headings like "FRIDAY - MATTERS RELATED..." being captured)
        if (re.search(r"(Mon|Tue|Wed|Thu|Fri|Sat|Sun)\w*", line, re.I)
                and re.search(r"\b\d{4}\b", line)):
            hearing_date = _clean_hearing_date(line)
        if re.search(r"HON.?BLE", line, re.I):
            j = re.sub(r"^Before\s*:", "", line, flags=re.I).strip()
            if j: judges.append(j)
        if re.search(r"CAUSELIST|CAUSE\s+LIST|MONTHLY\s+LIST|SUPPLEMENTARY|CJ.S\s+COURT",
                     line, re.I):
            if not re.search(r"IN\s+THE\s+HIGH\s+COURT|Sr\.No\.", line, re.I):
                causelist_type = _strip_causelist_suffix(line)
    return {"judges": judges, "causelist_type": causelist_type, "hearing_date": hearing_date}


# ── Words → rows ───────────────────────────────────────────────────────────────

def _words_to_rows(words, skip_top, col_fn):
    footer_y = float("inf")
    for w in words:
        if w["top"] > 798 or _RE_FOOTER.search(w["text"]):
            footer_y = min(footer_y, w["top"])
    rows = {}
    for w in words:
        if w["top"] < skip_top or w["top"] >= footer_y: continue
        b = round(w["top"] / ROW_TOLERANCE) * ROW_TOLERANCE
        if b not in rows: rows[b] = {"srno":"","case":"","party":"","adv":""}
        c = col_fn(w["x0"])
        rows[b][c] += (" " if rows[b][c] else "") + w["text"]
    return rows


# ── Party routing ──────────────────────────────────────────────────────────────

def _route_party(case, pt):
    if not pt: return
    s = pt.strip()
    if re.match(r"^Vs\.?$", s, re.I):
        case["petitioner"] = _fix_parties(case["petitioner"])
        case["_vs_seen"] = True
    elif re.match(r"^(&\s*Others\b|X=+X)", s, re.I):
        if case.get("_vs_seen") or case["respondent"]:
            case["respondent"] += (" " if case["respondent"] else "") + s
    elif s:
        if case.get("_vs_seen") or case["respondent"]:
            case["respondent"] += (" " if case["respondent"] else "") + s
        else:
            case["petitioner"] += " " + s


# ── Connected matters ──────────────────────────────────────────────────────────

def _extract_connected_details(raw):
    matches  = _RE_IA.findall(raw)
    connected = [_clean(m) for m in matches]
    clean_cn = re.sub(
        r"\s*&?\s*(?:IA|CM\.Appl|WMP|CMP|EA|OA|MA|SA|RP)\s*(?:No\.?)?\s*[\d/]+"
        r"(?:/\d+)?(?:\s*\([^)]{3,80}\))?", "", raw, flags=re.I)
    clean_cn = re.sub(r"\s{2,}", " ", clean_cn).strip().strip("&").strip()
    return clean_cn, connected


# ── Main PDF extraction ────────────────────────────────────────────────────────

def extract_cases_from_pdf(pdf_path):
    """Parse a Kerala HC cause-list PDF. Returns (header_info, cases_list)."""
    all_rows    = []
    header_info = {}
    # Default col_fn until we detect from page 0
    col_fn = _make_col_fn(_DEFAULT_SRNO_RIGHT, _DEFAULT_CASE_RIGHT, _DEFAULT_PARTY_RIGHT)

    with pdfplumber.open(pdf_path) as pdf:
        for i, page in enumerate(pdf.pages):
            words = page.extract_words(x_tolerance=3, y_tolerance=3)

            # BUG 1 FIX + BUG 2 FIX: detect header bottom AND column boundaries
            # on every page that has a full header, not just page 0.
            hb = _find_header_bottom(words)

            if hb is not None:
                # This page has a full table header — compute its own col_fn
                srno_r, case_r, party_r = _detect_column_boundaries(words)
                page_col_fn = _make_col_fn(srno_r, case_r, party_r)
                skip_top    = hb
                # Use page 0's col_fn as the persistent default for continuation pages
                if i == 0:
                    col_fn = page_col_fn
                hi = _extract_header_info(words, skip_top)
                if hi["judges"] and not header_info.get("judges"):
                    header_info = hi
            else:
                # Continuation page — use the last known col_fn
                page_col_fn = col_fn
                skip_top    = 40

            page_rows = _words_to_rows(words, skip_top, page_col_fn)
            for y in sorted(page_rows):
                all_rows.append(page_rows[y])

    cases, open_case, current_sec = [], None, ""
    in_remark, adv_row_tokens     = False, []

    def flush():
        nonlocal open_case, in_remark, adv_row_tokens
        if open_case is None: return
        for k in ("_cn_raw","petitioner","respondent","filingMode","purposeRemarks"):
            open_case[k] = _clean(open_case.get(k, ""))
        open_case["_cn_raw"] = _fix_word_breaks(open_case["_cn_raw"])
        open_case["_cn_raw"] = re.sub(r"(\d+)/\s+(\d)", r"\1/\2", open_case["_cn_raw"])
        cn_noise = re.compile(
            r"\s+(RECEIVED\.?|NOT\s+RECEIVED\.?|RECVD\.?|INTERIM\s+ORDER|ORDER\s+TILL"
            r"|BCF\s+PAID|SNC|TCR|ADMITTED[-\s]|PENDING|FD\s+OF|DAYS\b|STATEMENT\s+OF"
            r"|REMARKS?\s*:|R\d+\s*&|BY\s+R\d|SC[,;]\s|PAID[,;]\s|SECTION\.?$"
            r"|\d{2}[\./]\d{2}[\./]\d{4})", re.I)
        m = cn_noise.search(open_case["_cn_raw"])
        if m: open_case["_cn_raw"] = open_case["_cn_raw"][:m.start()].strip()
        base_cn, connected = _extract_connected_details(open_case["_cn_raw"])
        open_case["petitioner"] = _fix_parties(open_case["petitioner"])
        open_case["respondent"] = _fix_parties(open_case["respondent"])
        pet_adv, addl = _split_adv_column(adv_row_tokens)
        strip_roles = lambda s: _clean(re.sub(
            r"\b(PETITIONER|RESPONDENT|APPELLANT|APPLICANT)\s*:\s*","", s, flags=re.I))
        cases.append({
            "Item number":       open_case["Item number"],
            "Case number":       base_cn,
            "Petitioner":        open_case["petitioner"],
            "Respondent":        open_case["respondent"],
            "Advocate":          strip_roles(pet_adv),
            "AdditionalParties": strip_roles(addl),
            "Purpose / Remarks": open_case["purposeRemarks"],
            "Filing Mode":       open_case["filingMode"],
            "Connected details": connected,
            "Section":           open_case["section"],
            **({"Parent Item":   open_case["parentItem"]} if open_case.get("parentItem") else {}),
        })
        open_case = None; in_remark = False; adv_row_tokens = []

    def new_case(sr, cn, party, adv):
        return {
            "Item number": sr, "_cn_raw": cn,
            "petitioner":  _fix_parties(party) if party else "",
            "respondent":  "", "filingMode": "", "purposeRemarks": "",
            "section":     current_sec,
            "parentItem":  sr.split(".")[0] if "." in sr else "",
            "_vs_seen":    False,
        }

    for row in all_rows:
        sr  = _clean(row["srno"]); cn  = _clean(row["case"])
        pt  = _clean(row["party"]); adv = _clean(row["adv"])

        if _RE_HEADER.search(sr) or _RE_HEADER.search(cn):
            in_remark = False; continue
        # BUG 11 FIX: use .match() (with $ already in pattern) so only a complete
        # string match triggers a section reset. Also guard with `not in_remark` so
        # remark continuation rows can never accidentally reset the current section.
        if _RE_SECTION.match(cn) and not sr and not in_remark:
            current_sec = _clean_section(cn); in_remark = False; continue

        # ── Filing Mode row ────────────────────────────────────────────────────
        if _RE_FILING_MODE.match(cn):
            if open_case:
                # BUG 10 FIX: call _route_party for ALL pt values including "Vs".
                # _route_party handles "Vs" correctly (sets _vs_seen, adds nothing to fields).
                # The old code skipped "Vs" here which left _vs_seen=False → respondent
                # text then accumulated into the petitioner field on subsequent rows.
                _route_party(open_case, pt)
                if adv: adv_row_tokens.append(adv)
            in_remark = False; continue

        # ── BUG 8 FIX: "ONLINE-IA-1/2025-..." inline filing mode ──────────────
        if _RE_FILING_INLINE.match(cn) and open_case:
            mode = cn.split("-")[0].upper()
            if not open_case["filingMode"]: open_case["filingMode"] = mode
            # Treat the rest as a potential IA/connected matter token in cn_raw
            # by NOT adding it to _cn_raw but recording it for connected extraction
            _route_party(open_case, pt)
            if adv: adv_row_tokens.append(adv)
            in_remark = False; continue

        # ── ONLINE / OFFLINE row ───────────────────────────────────────────────
        if _RE_ONLINE.match(cn) and open_case:
            if not open_case["filingMode"]: open_case["filingMode"] = cn
            # BUG 10 FIX: call _route_party unconditionally for all pt values.
            # The old code had `if pt and not re.match(Vs, pt): _route_party(...)` which
            # silently swallowed "Vs" → _vs_seen never set → respondent ended up in
            # petitioner. _route_party already handles "Vs" safely.
            _route_party(open_case, pt)
            if adv: adv_row_tokens.append(adv)
            in_remark = False; continue

        # ── WITH / IN row ──────────────────────────────────────────────────────
        if _RE_WITH_IN.match(cn) and not sr and open_case:
            _route_party(open_case, pt)
            if adv: adv_row_tokens.append(adv)         # BUG 4 FIX
            continue

        # ── Remark row ─────────────────────────────────────────────────────────
        rm = _RE_REMARK.match(cn)
        if rm:
            if open_case:
                open_case["purposeRemarks"] = _clean(rm.group(1))
                in_remark = True
                _route_party(open_case, pt)
                if adv: adv_row_tokens.append(adv)
            continue

        # ── Remark continuation ────────────────────────────────────────────────
        remark_row = False
        if in_remark and open_case and cn and not sr:
            if re.match(r"^(&\s*(IA|CM\.Appl|WMP|CMP)|\()", cn, re.I):
                in_remark = False
            else:
                open_case["purposeRemarks"] += " " + cn
                remark_row = True

        # ── New case row ───────────────────────────────────────────────────────
        sr_match = _RE_SRNO.match(sr) if sr else None
        if sr_match:
            flush(); in_remark = False; adv_row_tokens = []
            open_case = new_case(sr_match.group(1), cn, pt, adv)
            if adv: adv_row_tokens.append(adv)
            continue

        if open_case is None: continue

        # ── Continuation row ───────────────────────────────────────────────────
        if cn and not remark_row:
            open_case["_cn_raw"] += " " + cn
        _route_party(open_case, pt)
        if adv: adv_row_tokens.append(adv)

    flush()

    last_sec = ""
    for case in cases:
        if case["Section"]: last_sec = case["Section"]
        elif last_sec: case["Section"] = last_sec

    return header_info, cases


# ── Global schema mapping ──────────────────────────────────────────────────────

def _to_global_schema(case, judge_str, causelist_type, court_number):
    out = {}
    if case.get("Case number"):        out["caseInfo"]            = case["Case number"]
    if judge_str:                      out["judge"]               = judge_str
    if causelist_type:                 out["causeListType"]       = causelist_type
    if court_number:                   out["courtNumber"]         = court_number
    if case.get("Petitioner"):         out["petitioners"]         = [case["Petitioner"]]
    if case.get("Respondent"):         out["respondents"]         = [case["Respondent"]]
    if case.get("Advocate"):           out["petitionerAdvocates"] = [case["Advocate"]]
    if case.get("AdditionalParties"):  out["additionalParties"]   = [case["AdditionalParties"]]
    if case.get("Purpose / Remarks"):  out["caseStage"]           = case["Purpose / Remarks"]
    if case.get("Connected details"):  out["connectedMatters"]    = case["Connected details"]
    additional = {}
    if case.get("Item number"):  additional["itemNumber"] = case["Item number"]
    if case.get("Filing Mode"):  additional["filingMode"] = case["Filing Mode"]
    if case.get("Section"):      additional["section"]    = case["Section"]
    if case.get("Parent Item"):  additional["parentItem"] = case["Parent Item"]
    if additional: out["additionalData"] = additional
    return out

def _derive_section_from_causelist(clt):
    if not clt: return ""
    s = re.sub(r"\s*(CAUSE\s*LIST|CAUSELIST)\s*$", "", clt, flags=re.I).strip()
    return re.sub(r"\s+\d+\s*$", "", s).strip().upper()


# ── HTTP helpers ───────────────────────────────────────────────────────────────

def _make_session(cookie=""):
    sess = requests.Session()
    sess.headers.update(HEADERS)
    try: sess.get(BASE_URL + "Casedetailssearch/viewCauselist", timeout=20)
    except Exception as e: log.warning("Session seed failed: %s", e)
    if cookie:
        for part in cookie.split(";"):
            part = part.strip()
            if "=" in part:
                k, v = part.split("=", 1)
                sess.cookies.set(k.strip(), v.strip())
    return sess

def _parse_json_response(payload):
    rows = []
    if isinstance(payload, dict):
        payload = payload.get("data", payload.get("aaData", []))
    if not isinstance(payload, list): return []
    for row in payload:
        if isinstance(row, list):
            bench, court, ctype = (_clean(str(row[i])) if len(row)>i else "" for i in range(3))
            action_html = str(row[3]) if len(row)>3 else ""
        elif isinstance(row, dict):
            bench = _clean(str(row.get("bench", row.get("0",""))))
            court = _clean(str(row.get("court_room", row.get("1",""))))
            ctype = _clean(str(row.get("cause_list_type", row.get("2",""))))
            action_html = str(row.get("action", row.get("3","")))
        else: continue
        pdf_url = ""
        m = re.search(r'href=["\']([^"\']*viewlist[^"\']*)["\']', action_html)
        if m:
            h = m.group(1).strip()
            pdf_url = h if h.startswith("http") else urljoin(BASE_URL, h)
        if bench or pdf_url:
            rows.append({"bench":bench,"courtRoom":court,"causeListType":ctype,"pdfUrl":pdf_url})
    return rows

def fetch_causelist_table(date_str, session):
    parts    = date_str.split("-")
    date_ymd = "%s-%s-%s"%(parts[2],parts[1],parts[0]) if len(parts)==3 else date_str
    POST_HDR = {
        "Referer":          BASE_URL+"Casedetailssearch/viewCauselist",
        "Content-Type":     "application/x-www-form-urlencoded",
        "X-Requested-With": "XMLHttpRequest",
    }
    resp = None
    for payload in [{"clist_date":date_ymd},{"clist_date":date_str},{"date":date_ymd}]:
        try:
            r = session.post(LIST_URL, data=payload, headers=POST_HDR, timeout=30)
            if r.status_code==200 and len(r.content)>500:
                resp=r; log.info("  Working payload: %s",payload); break
        except requests.RequestException as e:
            log.error("POST failed: %s",e); return []
    if resp is None: log.error("All payloads failed."); return []
    os.makedirs(DOWNLOAD_DIR,exist_ok=True)
    with open(os.path.join(DOWNLOAD_DIR,"debug_last_response.html"),"w",
              encoding="utf-8",errors="replace") as f:
        f.write(resp.text)
    raw=resp.text; ct=resp.headers.get("content-type",""); stripped=raw.strip()
    if "json" in ct or stripped.startswith("{") or stripped.startswith("["):
        try:
            result=_parse_json_response(resp.json())
            if result: log.info("Found %d entries via JSON.",len(result)); return result
        except Exception: pass
    soup=BeautifulSoup(raw,"html.parser")
    ajax_url=None
    for script in soup.find_all("script"):
        js=script.string or ""
        for pat in [r'ajax\s*:\s*["\']([^"\']+clist[^"\']*)["\']',
                    r'ajax\s*:\s*["\']([^"\']+Casedetail[^"\']*)["\']',
                    r'"ajax"\s*:\s*"([^"]+)"',
                    r'url\s*:\s*["\']([^"\']*causelist[^"\']*)["\']']:
            m=re.search(pat,js,re.I)
            if m:
                ajax_url=m.group(1).strip()
                if not ajax_url.startswith("http"): ajax_url=urljoin(BASE_URL,ajax_url)
                break
        if ajax_url: break
    if ajax_url:
        try:
            r2=session.post(ajax_url,
                            data={"draw":"1","start":"0","length":"500","clist_date":date_ymd},
                            headers=POST_HDR,timeout=30)
            if r2.status_code==200:
                result=_parse_json_response(r2.json())
                if result: log.info("Got %d rows from DataTables.",len(result)); return result
        except Exception: pass
    for suffix in ["getCauselistData","getlistData","clist_data","causelist_data","dynamicData"]:
        try:
            r2=session.post(BASE_URL+"index.php/Casedetailssearch/"+suffix,
                            data={"draw":"1","start":"0","length":"500","clist_date":date_ymd},
                            headers=POST_HDR,timeout=10)
            if r2.status_code==200 and len(r2.content)>200:
                result=_parse_json_response(r2.json())
                if result: log.info("Got %d rows from %s.",len(result),suffix); return result
        except Exception: pass
    table=soup.find("table",id="dynamic-table")
    if not table:
        for t in soup.find_all("table"):
            if any("Bench" in th.get_text() for th in t.find_all("th")): table=t; break
    if not table:
        for t in soup.find_all("table"):
            if t.find("a",href=lambda h:h and "viewlist" in h): table=t; break
    vlinks=[a["href"] for a in soup.find_all("a",href=True) if "viewlist" in a["href"]]
    if not table and vlinks:
        records=[]
        for a in soup.find_all("a",href=True):
            if "viewlist" not in a["href"]: continue
            h=a["href"].strip()
            url=h if h.startswith("http") else urljoin(BASE_URL,h)
            tr=a.find_parent("tr"); cells=tr.find_all("td") if tr else []
            records.append({
                "bench":         _clean(cells[0].get_text(" ",strip=True)) if cells else "",
                "courtRoom":     _clean(cells[1].get_text(" ",strip=True)) if len(cells)>1 else "",
                "causeListType": _clean(cells[2].get_text(" ",strip=True)) if len(cells)>2 else "",
                "pdfUrl":        url,
            })
        return records
    if not table: log.warning("Could not locate data table."); return []
    header_row=table.find("tr")
    ths=[th.get_text(strip=True).lower() for th in header_row.find_all("th")] if header_row else []
    def col_idx(kws,d):
        for i,h in enumerate(ths):
            if any(k in h for k in kws): return i
        return d
    bench_col=col_idx(["bench"],1); court_col=col_idx(["court","room"],2)
    type_col=col_idx(["cause","type"],3)
    records=[]
    for tr in table.find_all("tr"):
        cells=tr.find_all("td")
        if len(cells)<3: continue
        bench=_clean(cells[bench_col].get_text(" ",strip=True)) if len(cells)>bench_col else ""
        court=_clean(cells[court_col].get_text(" ",strip=True)) if len(cells)>court_col else ""
        ctype=_clean(cells[type_col].get_text(" ",strip=True))  if len(cells)>type_col  else ""
        pdf_url=""
        for cell in cells:
            for a in cell.find_all("a",href=True):
                h=a["href"].strip()
                if "viewlist" in h or h.lower().endswith(".pdf"):
                    pdf_url=h if h.startswith("http") else urljoin(BASE_URL,h); break
            if pdf_url: break
        if bench or pdf_url:
            records.append({"bench":bench,"courtRoom":court,"causeListType":ctype,"pdfUrl":pdf_url})
    log.info("Found %d entries in the table.",len(records)); return records

def download_pdf(url, session):
    os.makedirs(DOWNLOAD_DIR,exist_ok=True)
    filename=re.sub(r"[^A-Za-z0-9_\-.]","_",url.split("/")[-1])
    if not filename.endswith(".pdf"): filename+=".pdf"
    path=os.path.join(DOWNLOAD_DIR,filename)
    if os.path.exists(path) and os.path.getsize(path)>1000:
        log.info("  Already exists: %s",filename); return path
    try:
        r=session.get(url,timeout=60,stream=True); r.raise_for_status()
        with open(path,"wb") as f:
            for chunk in r.iter_content(8192): f.write(chunk)
        log.info("  Downloaded: %s  (%d KB)",filename,os.path.getsize(path)//1024)
        return path
    except Exception as e:
        log.error("  Download failed %s: %s",url,e); return None


# ── Main ───────────────────────────────────────────────────────────────────────

def main(date_str, cookie=""):
    try: datetime.strptime(date_str,"%d-%m-%Y")
    except ValueError: raise ValueError("Date must be DD-MM-YYYY, got: %r"%date_str)
    session=_make_session(cookie)
    log.info("Fetching cause list table for %s ...",date_str)
    table_rows=fetch_causelist_table(date_str,session)
    if not table_rows: log.warning("No table rows returned.")
    benches=[]
    for idx,row in enumerate(table_rows,1):
        log.info("[%d/%d]  %s | %s | %s",
                 idx,len(table_rows),row["bench"][:50],row["courtRoom"],row["causeListType"])
        cases,local_path,header_info=[],{},{}
        if row["pdfUrl"]:
            pdf_path=download_pdf(row["pdfUrl"],session)
            if pdf_path:
                local_path=pdf_path
                try:
                    header_info,cases=extract_cases_from_pdf(pdf_path)
                    log.info("  Extracted %d cases.",len(cases))
                except Exception as e:
                    log.error("  PDF extraction failed: %s",e)
            time.sleep(0.5)
        judges=header_info.get("judges",[])
        if not judges and row["bench"]:
            judges=[j.strip() for j in row["bench"].split(",") if j.strip()]
        judges_str     = ", ".join(judges) if judges else row["bench"]
        court_number   = row["courtRoom"]
        causelist_type = header_info.get("causelist_type") or row["causeListType"]
        hearing_date   = header_info.get("hearing_date","")
        fallback_sec   = _derive_section_from_causelist(causelist_type)
        cases_out=[]
        for c in cases:
            if not c.get("Section") and fallback_sec: c["Section"]=fallback_sec
            cases_out.append(_to_global_schema(c,judges_str,causelist_type,court_number))
        benches.append({
            "judge":judges_str,"courtNumber":court_number,
            "causeListType":causelist_type,"hearingDate":hearing_date,
            "localPdfPath":local_path,"cases":cases_out,
        })
    total_cases=sum(len(b["cases"]) for b in benches)
    result={
        "status":"success","date":date_str,
        "court":"High Court of Kerala at Ernakulam",
        "totalBenches":len(benches),"totalCases":total_cases,"benches":benches,
    }
    os.makedirs(DOWNLOAD_DIR,exist_ok=True)
    out_path=os.path.join(DOWNLOAD_DIR,"kerala_causelist_%s.json"%date_str)
    with open(out_path,"w",encoding="utf-8") as f:
        json.dump(result,f,indent=2,ensure_ascii=False)
    log.info("Done. %d benches, %d total cases -> %s",len(benches),total_cases,out_path)
    w=72; print("\n"+"-"*w)
    print("%-44s  %-10s  %-10s  CASES"%("JUDGE(S)","COURT","TYPE")); print("-"*w)
    for b in benches:
        print("%-44s  %-10s  %-10s  %d"%(
            b["judge"][:43],b["courtNumber"][:10],b["causeListType"][:10],len(b["cases"])))
    print("-"*w); print("Total: %d benches, %d cases"%(len(benches),total_cases))
    return result

if __name__=="__main__":
    import io
    sys.stdout=io.TextIOWrapper(sys.stdout.buffer,encoding="utf-8",errors="replace")
    sys.stderr=io.TextIOWrapper(sys.stderr.buffer,encoding="utf-8",errors="replace")
    main(os.getenv("CAUSELIST_DATE") or datetime.today().strftime("%d-%m-%Y"),
         cookie=os.getenv("KERALA_COOKIE",""))