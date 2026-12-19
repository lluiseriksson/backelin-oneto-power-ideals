#!/usr/bin/env python3
"""Parse real LaTeX cells in paper/main.tex and verify exact parity against
certs/verification_cert.json, lean/AuditAxioms.lean, branding rules, and
pdflatex log cleanliness (if paper/main.log exists).
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
LOG_PATH = ROOT / "paper" / "main.log"
CERT_PATH = ROOT / "certs" / "verification_cert.json"
AUDIT_PATH = ROOT / "lean" / "AuditAxioms.lean"


def extract_table_body(tex: str, label: str) -> str:
    idx = tex.index(f"\\label{{{label}}}")
    start = tex.index("\\midrule", idx) + len("\\midrule")
    end = tex.index("\\bottomrule", start)
    return tex[start:end].strip()


def clean_cell(s: str) -> str:
    s = s.strip()
    s = s.replace("$", "").replace("\\;", " ").replace("\\,", " ")
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def parse_socle_cell(cell: str) -> dict[int, int]:
    out: dict[int, int] = {}
    for part in clean_cell(cell).split(","):
        part = part.strip()
        if not part:
            continue
        deg_s, dim_s = part.split(":")
        out[int(deg_s.strip())] = int(dim_s.strip())
    return out


def check_tables(tex: str, cert: dict) -> tuple[int, int]:
    # Table 1: tab:direct
    direct_map = {(r["k"], r["n"], r["d"]): r for r in cert["table1"]}
    body1 = extract_table_body(tex, "tab:direct")
    rows1 = [ln.strip() for ln in body1.splitlines() if ln.strip()]
    checked1 = 0
    for row in rows1:
        assert row.endswith("\\\\"), f"Unexpected Table 1 row: {row}"
        cols = [clean_cell(c) for c in row[:-2].split("&")]
        assert len(cols) == 9, f"Expected 9 columns in Table 1, got {len(cols)}: {cols}"
        m = re.match(r"^\((\d+),\s*(\d+),\s*(\d+)\)$", cols[0])
        assert m is not None, f"Bad triple cell: {cols[0]}"
        key = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        assert key in direct_map, f"Triple {key} missing from table1"
        rec = direct_map[key]
        assert int(cols[1]) == rec["D"], f"D mismatch for {key}"
        assert int(cols[2]) == rec["top_deg"], f"top_deg mismatch for {key}"
        assert int(cols[3]) == rec["mu_maps_checked"], f"mu_maps mismatch for {key}"
        assert int(cols[4]) == rec["t_max"], f"t_max mismatch for {key}"
        hf_parsed = [int(x.strip()) for x in cols[5].strip("()").split(",")]
        assert hf_parsed == rec["hf"], f"hf mismatch for {key}: {hf_parsed} vs {rec['hf']}"
        expected_soc = {deg: rec["socle"][deg] for deg in rec["nonzero_soc_degs"]}
        assert parse_socle_cell(cols[6]) == expected_soc, (
            f"socle_dims mismatch for {key}: {parse_socle_cell(cols[6])} vs {expected_soc}"
        )
        assert cols[7] == ("Yes" if rec["level"] else "No"), f"level mismatch for {key}"
        assert cols[8] == ("Yes" if rec["gorenstein"] else "No"), f"gorenstein mismatch for {key}"
        checked1 += 1
    assert checked1 == len(cert["table1"]) == 14, f"Expected 14 rows in Table 1, got {checked1}"

    # Table 2: tab:socle-profiles
    profile_map = {(r["k"], r["n"], r["d"]): r for r in cert["table2"]}
    body2 = extract_table_body(tex, "tab:socle-profiles")
    rows2 = [ln.strip() for ln in body2.splitlines() if ln.strip()]
    checked2 = 0
    for row in rows2:
        assert row.endswith("\\\\"), f"Unexpected Table 2 row: {row}"
        cols = [clean_cell(c) for c in row[:-2].split("&")]
        assert len(cols) == 7, f"Expected 7 columns in Table 2, got {len(cols)}: {cols}"
        m = re.match(r"^\((\d+),\s*(\d+),\s*(\d+)\)$", cols[0])
        assert m is not None, f"Bad triple cell: {cols[0]}"
        key = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        assert key in profile_map, f"Triple {key} missing from table2"
        rec = profile_map[key]
        assert int(cols[1]) == rec["D"], f"D mismatch in Table 2 for {key}"
        assert int(cols[2]) == rec["top_deg"], f"top_deg mismatch in Table 2 for {key}"
        assert int(cols[3]) == rec["t_max"], f"t_max mismatch in Table 2 for {key}"
        expected_soc = {item["deg"]: item["dim"] for item in rec["socle_nonzero"]}
        assert parse_socle_cell(cols[4]) == expected_soc, (
            f"socle_dims mismatch in Table 2 for {key}"
        )
        assert int(cols[5]) == rec["total_socle_dim"], f"total_socle mismatch in Table 2 for {key}"
        assert cols[6] == ("Yes" if rec["level"] else "No"), f"level mismatch in Table 2 for {key}"
        checked2 += 1
    assert checked2 == len(cert["table2"]) == 10, f"Expected 10 rows in Table 2, got {checked2}"
    return checked1, checked2


def check_summary_counts(tex: str, cert: dict) -> None:
    assert f"{cert['direct_q_cases_verified']} triples" in tex
    assert f"{cert['total_mu_maps_verified']} maps" in tex
    assert f"{cert['apolarity_orthogonality_cases']} triples" in tex
    assert f"{cert['telescoping_antiderivative_cases']} pairs" in tex
    assert f"{cert['combinatorial_identity_pairs_verified']} tuples" in tex


def check_lean_inventory(tex: str) -> int:
    audit_src = AUDIT_PATH.read_text(encoding="utf-8")
    audited = re.findall(r"#print axioms BackelinOneto\.([A-Za-z0-9_]+)", audit_src)
    assert len(audited) == 24, f"Expected 24 audited theorems, got {len(audited)}"

    body = extract_table_body(tex, "tab:lean")
    tex_names = []
    for row in body.splitlines():
        row = row.strip()
        if not row:
            continue
        m = re.match(r"^\\texttt\{([^}]+)\}", row)
        assert m is not None, f"Bad Lean table row: {row}"
        tex_names.append(m.group(1).replace("\\_", "_"))
    assert tex_names == audited, f"Lean table mismatch:\n  tex={tex_names}\n  audited={audited}"
    return len(tex_names)


def check_branding_and_style(tex: str) -> None:
    assert "\\author{Lluis Eriksson}" in tex, "Canonical author missing"
    assert "pdfauthor={Lluis Eriksson}" in tex, "Canonical pdfauthor missing"
    for bad in ["Lluís", "Llu\\'i", "—", "–"]:
        assert bad not in tex, f"Forbidden token {bad!r} found in paper/main.tex"
    for idx, line in enumerate(tex.splitlines(), 1):
        if line.lstrip().startswith("%"):
            continue
        assert "--" not in line, f"Double-hyphen '--' found at line {idx}: {line}"
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded 40-hex commit SHA found in paper/main.tex"


def check_pdflatex_log() -> str:
    if not LOG_PATH.exists():
        return "SKIPPED (no main.log in CI)"
    log = LOG_PATH.read_text(encoding="utf-8", errors="ignore")
    hits = [
        ln for ln in log.splitlines()
        if re.search(r"Warning|Overfull|Underfull|Error|^!", ln)
    ]
    assert not hits, f"pdflatex log not clean ({len(hits)} issues): {hits[:5]}"
    return "CLEAN (0 warnings/boxes)"


def main() -> int:
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    n1, n2 = check_tables(tex, cert)
    check_summary_counts(tex, cert)
    n_lean = check_lean_inventory(tex)
    check_branding_and_style(tex)
    log_status = check_pdflatex_log()
    print(f"TABLE1_ROWS_VERIFIED = {n1}")
    print(f"TABLE2_ROWS_VERIFIED = {n2}")
    print(f"LEAN_TABLE_THEOREMS_VERIFIED = {n_lean}")
    print(f"PDFLATEX_LOG_STATUS = {log_status}")
    print("TEX_PARITY_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
