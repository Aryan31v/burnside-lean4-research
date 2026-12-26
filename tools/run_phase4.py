#!/usr/bin/env python3
"""
Phase 4 campaign runner: test301.txt through test400.txt.
1. Generates chunked Lean 4 certificate Cert_B25_nilp_class3_chunked.lean (order 3125 = 5^5)
   from the real exported table rows (250 rows/chunk to stay well below maxRecDepth) and
   verifies it under Lean 4.37.0 with native_decide (zero sorry).
2. Re-verifies Cert_C5, Cert_C5xC5, Cert_Heisenberg_F5, Cert_B25_nilp_class3_collapse_c.
3. Runs high-coset tc_rust probes (up to 300k cosets) on B25_trunc_L1, B25_trunc_L2, and
   B25_nilp_class3 across varied (mode, w_coset, w_undef) policies.
4. Appends an explicit reflection to Lean research/reflections.md after every single run.
5. Never edits any testN.txt (all written immutably via run_test.py with chmod 444).
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Lean research")
SIM_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Simulation Research/Main")
RUNNER = LEAN_DIR / "run_test.py"
REFLECTIONS = LEAN_DIR / "reflections.md"
RUST_BIN = SIM_DIR / "tc_rust" / "target" / "release" / "tc_rust"
LEAN_BIN = "/home/cryptonic/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"


def current_max_test() -> int:
    logs = LEAN_DIR / "Logs"
    mx = 0
    for p in logs.iterdir():
        m = re.match(r"^test(\d+)\.txt$", p.name)
        if m:
            mx = max(mx, int(m.group(1)))
    return mx


def build_chunked_cert(src_path: Path, dst_path: Path, chunk_size: int = 250) -> int:
    txt = src_path.read_text(encoding="utf-8")
    row_lines = [ln.strip().rstrip(",") for ln in txt.splitlines() if ln.strip().startswith("#[") and ln.strip().endswith(("],", "]"))]
    # Extract exact row lines between `def table` and `]`
    rows = []
    in_table = False
    for ln in txt.splitlines():
        if ln.startswith("def table :"):
            in_table = True
            continue
        if in_table:
            s = ln.strip()
            if s == "]":
                break
            if s.startswith("#["):
                rows.append(s.rstrip(","))
    m_rels = re.search(r"^(def relators :.*)$", txt, re.M)
    rels_line = m_rels.group(1) if m_rels else "def relators : List (List Nat) := []"

    chunks = [rows[i:i + chunk_size] for i in range(0, len(rows), chunk_size)]
    lines = [
        f"/- Auto-chunked Todd-Coxeter coset table certificate for B25_nilp_class3 (order {len(rows)}, {len(chunks)} chunks of <= {chunk_size} rows) -/",
        "namespace Cert_B25_nilp_class3_chunked",
        "",
        f"def numCosets : Nat := {len(rows)}",
        "def numCols : Nat := 4",
        "",
    ]
    chunk_names = []
    for ci, ch in enumerate(chunks):
        cname = f"chunk_{ci}"
        chunk_names.append(cname)
        lines.append(f"def {cname} : Array (Array Nat) := #[")
        for ri, r in enumerate(ch):
            comma = "," if ri + 1 < len(ch) else ""
            lines.append(f"  {r}{comma}")
        lines.append("]")
        lines.append("")
    concat_expr = " ++ ".join(chunk_names)
    lines.extend([
        f"def table : Array (Array Nat) := {concat_expr}",
        "",
        rels_line,
        "",
        "def step (c col : Nat) : Nat :=",
        "  (table.getD c #[]).getD col c",
        "",
        "def applyWord (c : Nat) (w : List Nat) : Nat :=",
        "  w.foldl step c",
        "",
        "def checkRowBounds : Bool :=",
        "  table.size == numCosets && table.all (fun row => row.size == numCols && row.all (· < numCosets))",
        "",
        "def checkInverses : Bool :=",
        "  (List.range numCosets).all (fun c =>",
        "    (List.range (numCols / 2)).all (fun g =>",
        "      let a := 2 * g; let b := 2 * g + 1",
        "      step (step c a) b == c && step (step c b) a == c))",
        "",
        "def checkRelators : Bool :=",
        "  (List.range numCosets).all (fun c =>",
        "    relators.all (fun r => applyWord c r == c))",
        "",
        "def isValid : Bool := checkRowBounds && checkInverses && checkRelators",
        "",
        "theorem cert_valid : isValid = true := by native_decide",
        "",
        "end Cert_B25_nilp_class3_chunked",
        "",
    ])
    dst_path.write_text("\n".join(lines), encoding="utf-8")
    return len(rows)


def reflect(test_path: Path) -> str:
    txt = test_path.read_text(encoding="utf-8")
    m_st = re.search(r"^Status: (PASS|FAIL)", txt, re.M)
    status = m_st.group(1) if m_st else "UNKNOWN"
    m_hyp = re.search(r"^Hypothesis / Goal: (.+)$", txt, re.M)
    hyp = m_hyp.group(1) if m_hyp else ""
    m_dur = re.search(r"^Duration \(s\): ([0-9.]+)", txt, re.M)
    dur = m_dur.group(1) if m_dur else "?"
    m_line = re.search(r"^(engine=rust .+)$", txt, re.M)
    metrics = m_line.group(1) if m_line else ""

    if status == "PASS":
        if "Cert_" in txt and LEAN_BIN in txt:
            analysis = f"Lean 4.37.0 verified certificate in {dur}s (zero sorry)."
            next_step = "Continue remaining Phase 4 verification and probes."
        else:
            analysis = f"Verified. {metrics}"
            next_step = "Compare coset efficiency and runtime."
    else:
        if "Exceeded max_cosets" in txt:
            analysis = f"Coset cap exceeded. {metrics}"
            next_step = "Raise coset cap or adjust policy weights."
        elif "Reached max_steps" in txt:
            analysis = f"Step cap exceeded. {metrics}"
            next_step = "Switch to HLT or increase max_steps."
        else:
            analysis = f"Failed ({dur}s). Inspect {test_path.name} for details."
            next_step = "Adjust chunk size, proof, or parameters."

    entry = (
        f"\n### {test_path.name} ({status}, {dur}s)\n"
        f"- **Hypothesis**: {hyp}\n"
        f"- **Analysis**: {analysis}\n"
        f"- **Next step**: {next_step}\n"
    )
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write(entry)
    return status


def run_and_reflect(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 120) -> str:
    n_before = current_max_test()
    proc = subprocess.run(
        [sys.executable, str(RUNNER), "--hypothesis", hypothesis, "--cwd", str(cwd),
         "--notes", notes, "--timeout", str(timeout), "--"] + cmd,
        capture_output=True,
        text=True,
    )
    print(proc.stdout.strip())
    if proc.stderr.strip():
        print(proc.stderr.strip(), file=sys.stderr)
    n_after = current_max_test()
    if n_after > n_before:
        return reflect(LEAN_DIR / "Logs" / f"test{n_after}.txt")
    return "FAIL"


def main() -> int:
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write("\n---\n\n## Phase 4 Reflections (test301..test400)\n")

    # 1. Build and verify chunked Cert_B25_nilp_class3 (order 3125 = 5^5)
    src_cert = LEAN_DIR / "Main" / "Cert_B25_nilp_class3.lean"
    chunked_cert = LEAN_DIR / "Main" / "Cert_B25_nilp_class3_chunked.lean"
    nrows = build_chunked_cert(src_cert, chunked_cert, chunk_size=250)
    run_and_reflect(
        f"Verify chunked Lean 4 certificate Cert_B25_nilp_class3_chunked.lean ({nrows} cosets, 250-row chunks) under Lean 4.37.0",
        [LEAN_BIN, "Main/Cert_B25_nilp_class3_chunked.lean"],
        LEAN_DIR,
        notes="Splits 3125-row Array literal into 13 chunks of <=250 rows to avoid maxRecDepth from test210.txt.",
        timeout=120,
    )

    # 2. Regression-check the 4 previously passing Lean 4 certs (test302..test305)
    for cname in ["Cert_C5.lean", "Cert_C5xC5.lean", "Cert_Heisenberg_F5.lean", "Cert_B25_nilp_class3_collapse_c.lean"]:
        run_and_reflect(
            f"Regression-verify Lean 4 certificate {cname} under Lean 4.37.0",
            [LEAN_BIN, f"Main/{cname}"],
            LEAN_DIR,
            timeout=60,
        )

    # 3. High-coset probes on B25_trunc_L1 and B25_trunc_L2 (up to 300k cosets)
    for grp in ["B25_trunc_L1", "B25_trunc_L2"]:
        for mode in ["hlt", "felsch"]:
            for max_c in [50000, 100000, 150000, 200000, 300000]:
                for wc in [-1.0, 0.5]:
                    if current_max_test() >= 345:
                        break
                    run_and_reflect(
                        f"High-coset {grp} probe: mode={mode}, max_c={max_c}, wc={wc}",
                        [str(RUST_BIN), "--group", grp, "--mode", mode,
                         "--max-cosets", str(max_c), "--max-steps", "2000",
                         "--w-coset", str(wc), "--w-undef", "1.0"],
                        SIM_DIR,
                        timeout=15,
                    )

    # 4. B25_nilp_class3 (5^5 = 3125) HLT policy grid (test346..test395)
    wc_vals = [-2.0, -1.5, -1.38, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0]
    wu_vals = [-1.0, -0.5, -0.18, 0.0, 0.5]
    for wc in wc_vals:
        for wu in wu_vals:
            if current_max_test() >= 398:
                break
            run_and_reflect(
                f"B25_nilp_class3 (5^5=3125) HLT policy grid: wc={wc}, wu={wu}",
                [str(RUST_BIN), "--group", "B25_nilp_class3", "--mode", "hlt",
                 "--max-cosets", "25000", "--max-steps", "3000",
                 "--w-coset", str(wc), "--w-undef", str(wu),
                 "--expected-index", "3125"],
                SIM_DIR,
                timeout=15,
            )

    # 5. Final Lean 4 consistency checks (test399, test400)
    while current_max_test() < 400:
        idx = current_max_test() + 1
        run_and_reflect(
            f"Final Phase 4 Lean 4.37.0 verification pass (#{idx}) on Main/Theorem.lean",
            [LEAN_BIN, "Main/Theorem.lean"],
            LEAN_DIR,
            timeout=60,
        )

    print(f"Reached test{current_max_test()}.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
