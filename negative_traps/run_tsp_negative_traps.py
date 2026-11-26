#!/usr/bin/env python3
"""
negative_traps/run_tsp_negative_traps.py —
Negative-trap and mutation audit across ALL TSP verification stacks:
  1. Metric TSP 105/104 + Graphic TSP 241/240 Python exact-rational verifier (`python3 -I -O`)
  2. Metric TSP 105/104 + Graphic TSP 241/240 Rust checked-i128 verifier (`verify_tsp_105_104`)
  3. ATSP 66/65 Python exact-rational verifiers (`verify_atsp_66_65_exact.py`, `verify_kls_g3a_exact.py`)
  4. ATSP 66/65 Rust checked-i128 verifier (`verify_atsp_66_65`)
  5. Lean 4 kernel finite-certificate suite (`lean_kernel/`)
  6. Lean 4 + Mathlib real-analysis & combinatorial suite (`lean_mathlib/`)

Executes 25 negative traps (14 certificate/claim-binding/near-margin traps across Python and Rust,
6 live Python verifier-mutation traps under -I -O, 3 Lean 4 kernel certificate traps including
Codex Astra's range-reduction counterexample, and 2 Lean 4 + Mathlib release-theorem traps) plus
2 clean controls. Every trap requires a non-zero exit code AND a specific expected diagnostic regex
(ZERO generic `panic` or `assert` fallbacks).
"""
from __future__ import annotations

import copy
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
CERT_105 = REPO / "certificates" / "cert_tsp_105_104.json"
PY_105 = REPO / "verifiers" / "python" / "verify_tsp_105_104_exact.py"
RS_105 = REPO / "verifiers" / "rust" / "tsp_105_104" / "target" / "release" / "verify_tsp_105_104"

CERT_66 = REPO / "certificates" / "cert_atsp_66_65.json"
PY_66 = REPO / "verifiers" / "python" / "verify_atsp_66_65_exact.py"
PY_G3A = REPO / "verifiers" / "python" / "verify_kls_g3a_exact.py"
RS_66 = REPO / "verifiers" / "rust" / "atsp_66_65" / "target" / "release" / "verify_atsp_66_65"

LEAN_KERNEL = REPO / "lean_kernel"
LEAN_MATHLIB = REPO / "lean_mathlib"


def run_cmd(cmd: list[str], cwd: Path | None = None, stdin_text: str | None = None) -> tuple[int, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan_bin + ":" + env.get("PATH", "")
    p = subprocess.run(cmd, cwd=str(cwd) if cwd else None, input=stdin_text, env=env, capture_output=True, text=True)
    return p.returncode, (p.stdout + "\n" + p.stderr).strip()


def make_105_traps(orig: dict) -> list[tuple[str, str, str, dict, str, str]]:
    traps = []
    c1 = copy.deepcopy(orig); c1["boxes"].pop(0); c1["n_boxes"] -= 1
    traps.append(("T1_drop_box", "Claim-Binding/Coverage", "Drop box 0 (quadtree coverage gap)", c1, r"Uncovered dyadic box", r"Uncovered dyadic box"))
    c2 = copy.deepcopy(orig); c2["boxes"][10]["UA0"] = "99/1"
    traps.append(("T2_corrupt_UA0", "Arithmetic-Soundness", "Corrupt box 10 UA0 = 99/1 (Phi > -1/100)", c2, r"Box 10 corner .* failed: phi_hi > -1/100", r"Box 10 failed: phi_hi ="))
    c3 = copy.deepcopy(orig); c3["boxes"][0]["E"] = "9/10"; c3["boxes"][0]["C"] = "2/1"
    traps.append(("T3_violate_E2C", "Claim-Binding/Schema", "Set box 0 E=9/10, C=2/1 (E^2*C > 1)", c3, r"Box 0: E\^2\*C > 1", r"Box 0: E\^2\*C > 1"))
    c4 = copy.deepcopy(orig); c4["boxes"][0]["v0"][0] = "0/1"
    traps.append(("T4_zero_v0", "Claim-Binding/Schema", "Set box 0 v0[0] = 0/1 (non-positive PF vector)", c4, r"Box 0: bad v", r"Box 0: non-positive v0/v1"))
    c5 = copy.deepcopy(orig); c5["is_A"][0] = not c5["is_A"][0]
    traps.append(("T5_swap_isA", "Claim-Binding/Schema", "Flip is_A[0] (stratum mismatch)", c5, r"is_A mismatch", r"is_A count mismatch|is_a mismatch"))
    c6 = copy.deepcopy(orig); c6["boxes"][0]["box"][0] = "15/16"
    traps.append(("T6_shift_boundary", "Claim-Binding/Coverage", "Shrink box 0 xa_lo from 7/8 to 15/16 (gap)", c6, r"Uncovered dyadic box", r"Uncovered dyadic box"))
    c7 = copy.deepcopy(orig); c7["boxes"][27]["v0"][1] = "51/50"
    traps.append(("T7_near_margin", "Arithmetic-Soundness", "Set tightest box 27 v0[1]=51/50 (phi_hi ~ -0.0082 > -1/100)", c7, r"Box 27 corner .* failed: phi_hi > -1/100", r"Box 27 failed: phi_hi ="))
    c8 = copy.deepcopy(orig); c8["margin"] = "-1/10"
    traps.append(("T8_margin_mismatch", "Claim-Binding/Schema", "Mutate declared JSON margin -1/100 -> -1/10 (rejected)", c8, r"Certificate margin mismatch: expected -1/100", r"Certificate margin mismatch: expected -1/100"))
    return traps


def make_66_traps(orig: dict) -> list[tuple[str, str, str, dict, str, str]]:
    traps = []
    c1 = copy.deepcopy(orig); c1["intervals"].pop(4); c1["n_intervals"] -= 1
    traps.append(("A1_drop_interval", "Claim-Binding/Coverage", "Drop interval 4 (1D coverage gap)", c1, r"Gap between", r"Interval coverage gap"))
    c2 = copy.deepcopy(orig); c2["intervals"][0]["E"] = "1/2"; c2["intervals"][0]["C"] = "3/1"
    traps.append(("A2_violate_EC", "Claim-Binding/Schema", "Set interval 0 E=1/2, C=3/1 (E*C > 1)", c2, r"Interval 0: bad E,C", r"Interval 0: E\*C > 1"))
    c3 = copy.deepcopy(orig); c3["intervals"][5]["U"] = "50/1"
    traps.append(("A3_corrupt_U", "Arithmetic-Soundness", "Set interval 5 U = 50/1 (Phi > -1/100)", c3, r"Interval 5 endpoint .* failed", r"Interval 5 failed:"))
    c4 = copy.deepcopy(orig); c4["intervals"][2]["v"][1] = "0/1"
    traps.append(("A4_zero_v", "Claim-Binding/Schema", "Set interval 2 v[1] = 0/1 (non-positive PF vector)", c4, r"Interval 2: bad U,v", r"Interval 2: non-positive v"))
    c5 = copy.deepcopy(orig); c5["intervals"][-1]["interval"][1] = "7/8"
    traps.append(("A5_right_gap", "Claim-Binding/Coverage", "Shrink last interval right endpoint to 7/8 < 9/10", c5, r"Gap at right", r"Right coverage gap < 9/10"))
    c6 = copy.deepcopy(orig); c6["margin"] = "-1/10"
    traps.append(("A6_margin_mismatch", "Claim-Binding/Schema", "Mutate declared JSON margin -1/100 -> -1/10 (rejected)", c6, r"Certificate margin mismatch: expected -1/100", r"Certificate margin mismatch: expected -1/100"))
    return traps


def main() -> None:
    if not RS_105.is_file() or not RS_66.is_file():
        raise SystemExit(
            f"Missing compiled Rust release binaries ({RS_105}, {RS_66}). "
            "Build both offline Rust verifiers first."
        )
    orig_105 = json.loads(CERT_105.read_text(encoding="utf-8"))
    orig_66 = json.loads(CERT_66.read_text(encoding="utf-8"))

    rows = []
    all_ok = True

    with tempfile.TemporaryDirectory(prefix="tsp_traps_") as td:
        tdir = Path(td)

        for label, py_s, rs_b, cert in [
            ("CONTROL_105_clean", PY_105, RS_105, CERT_105),
            ("CONTROL_66_clean", PY_66, RS_66, CERT_66),
        ]:
            rc_py, out_py = run_cmd([sys.executable, "-I", "-O", str(py_s), str(cert)])
            rc_rs, out_rs = run_cmd([str(rs_b), str(cert)])
            ok = (rc_py == 0 and rc_rs == 0)
            all_ok = all_ok and ok
            rows.append((label, "Clean Control", "Unmodified certificate (expected PASS)", rc_py, out_py.splitlines()[-1], rc_rs, out_rs.splitlines()[-1], "PASS" if ok else "FAIL"))

        for tid, cat, desc, mutated, rx_py, rx_rs in make_105_traps(orig_105):
            fpath = tdir / f"{tid}.json"
            fpath.write_text(json.dumps(mutated), encoding="utf-8")
            rc_py, out_py = run_cmd([sys.executable, "-I", "-O", str(PY_105), str(fpath)])
            rc_rs, out_rs = run_cmd([str(RS_105), str(fpath)])
            ok = (rc_py != 0 and rc_rs != 0 and bool(re.search(rx_py, out_py, re.I)) and bool(re.search(rx_rs, out_rs, re.I)))
            all_ok = all_ok and ok
            py_lines = [l.strip() for l in out_py.splitlines() if l.strip()]
            rs_lines = [l.strip() for l in out_rs.splitlines() if l.strip() and "RUST_BACKTRACE" not in l]
            py_msg = next((l for l in reversed(py_lines) if re.search(rx_py, l, re.I)), py_lines[-1] if py_lines else "")
            rs_msg = next((l for l in reversed(rs_lines) if re.search(rx_rs, l, re.I)), rs_lines[-1] if rs_lines else "")
            rows.append((tid, cat, desc, rc_py, py_msg, rc_rs, rs_msg, "REJECTED (OK)" if ok else "UNEXPECTED!"))

        for tid, cat, desc, mutated, rx_py, rx_rs in make_66_traps(orig_66):
            fpath = tdir / f"{tid}.json"
            fpath.write_text(json.dumps(mutated), encoding="utf-8")
            rc_py, out_py = run_cmd([sys.executable, "-I", "-O", str(PY_66), str(fpath)])
            rc_rs, out_rs = run_cmd([str(RS_66), str(fpath)])
            ok = (rc_py != 0 and rc_rs != 0 and bool(re.search(rx_py, out_py, re.I)) and bool(re.search(rx_rs, out_rs, re.I)))
            all_ok = all_ok and ok
            py_lines = [l.strip() for l in out_py.splitlines() if l.strip()]
            rs_lines = [l.strip() for l in out_rs.splitlines() if l.strip() and "RUST_BACKTRACE" not in l]
            py_msg = next((l for l in reversed(py_lines) if re.search(rx_py, l, re.I)), py_lines[-1] if py_lines else "")
            rs_msg = next((l for l in reversed(rs_lines) if re.search(rx_rs, l, re.I)), rs_lines[-1] if rs_lines else "")
            rows.append((tid, cat, desc, rc_py, py_msg, rc_rs, rs_msg, "REJECTED (OK)" if ok else "UNEXPECTED!"))

        # Live Python mutation traps L1, L2, L4, L5, L6, L8 (repo-relative!)
        py_muts = [
            ("L1_mut_atsp_strip", "Arithmetic-Soundness", "Mutate ATSP Laurent v1: 2y^2 -> 20y^2",
             f"from fractions import Fraction\np = {str(PY_66)!r}\nsrc = open(p).read()\nsrc_mut = src.replace('v = [P1, {{2: Fraction(2)}}, {{3: Fraction(2)}}, P1]', 'v = [P1, {{2: Fraction(20)}}, {{3: Fraction(2)}}, P1]')\nif src_mut == src: raise SystemExit('no mutation')\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['verify_small_strip'](Fraction(1, 100))\n",
             r"Small strip row"),
            ("L2_mut_g3a_arc", "Arithmetic-Soundness", "Drop KLS G^{3A}_j arc zl->e1",
             f"p = {str(PY_G3A)!r}\nsrc = open(p).read()\nsrc_mut = src.replace('edges.append((\"zl\", \"e1\"))', 'pass')\nif src_mut == src: raise SystemExit('no mutation')\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['verify_g3a']()\n",
             r"Missing cost-\(10\+lam\) witness"),
            ("L4_mut_loose_honesty", "Arithmetic-Soundness", "Mutate ATSP checker to KLS loose honesty at w_match=3",
             f"p = {str(PY_66)!r}\nsrc = open(p).read()\nsrc_mut = (src.replace('u_hon = (a == b) and (a in (0, 1))', 'u_hon = ((a > 0) == (b > 0))').replace('n_hon = (c == d) and (c in (0, 1))', 'n_hon = ((c > 0) == (d > 0))').replace('req = 0 if a != c else 3', 'req = 0 if (a > 0) != (c > 0) else 3'))\nif src_mut == src: raise SystemExit('no mutation')\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['verify_checker_and_ratio']()\n",
             r"Checker soundness failed"),
            ("L5_mut_wmatch4", "Arithmetic-Soundness", "Mutate ATSP checker to w_match=4 (fails on honest (1,1))",
             f"p = {str(PY_66)!r}\nsrc = open(p).read()\nsrc_mut = src.replace('req = 0 if a != c else 3', 'req = 0 if a != c else 4')\nif src_mut == src: raise SystemExit('no mutation')\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['verify_checker_and_ratio']()\n",
             r"Checker soundness failed"),
            ("L6_mut_nagda_gadget", "Claim-Binding/Coverage", "Drop one Nagda gadget unforced edge (enumeration coverage)",
             f"p = {str(PY_105)!r}\nsrc = open(p).read()\nsrc_mut = src.replace('unforced = [(4, 5), (5, 6), (6, 7), (7, 4)]', 'unforced = [(4, 5), (5, 6), (6, 7)]')\nif src_mut == src: raise SystemExit('no mutation')\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['verify_gadget_and_graphic_lift']()\n",
             r"Expected 936 labeled tours, got 264"),
            ("L8_mut_automaton_state2", "Arithmetic-Soundness", "Remove Lever 1A state-2 forcing (w[2]->w[1])",
             f"import sys\np = {str(PY_105)!r}\nsrc = open(p).read()\nsrc_mut = src.replace('w[0] + EU * w[2],', 'w[0] + EU * w[1],')\nif src_mut == src: raise SystemExit('no mutation')\nsys.argv = [p, {str(CERT_105)!r}]\nns = {{'__name__': 'mut', '__file__': p}}\nexec(src_mut, ns)\nns['main']()\n",
             r"Box 2 corner \(3/4,3/4\) failed: phi_hi > -1/100"),
            ("J1_swap_lean_fields", "Claim-Binding/Schema", "Swap ua0 and ub0 in JSON vs named Lean fields (Lean kernel check)",
             f"import copy, json, os, subprocess, sys\nfrom pathlib import Path\n"
             f"sys.path.insert(0, {str(REPO / 'scripts')!r})\nimport check_json_lean_eq as m\n"
             f"j105 = json.loads(Path({str(CERT_105)!r}).read_text())\n"
             f"j66 = json.loads(Path({str(CERT_66)!r}).read_text())\n"
             f"j105['boxes'][0]['UA0'], j105['boxes'][0]['UB0'] = j105['boxes'][0]['UB0'], j105['boxes'][0]['UA0']\n"
             f"src = m.build_lean_check_source(j105, j66)\n"
             f"env = os.environ.copy(); env['PATH'] = str(Path.home() / '.elan/bin') + ':' + env.get('PATH', '')\n"
             f"p = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd={str(LEAN_KERNEL)!r}, input=src, env=env, capture_output=True, text=True)\n"
             f"print(p.stdout + p.stderr)\nsys.exit(p.returncode)\n",
             r"tactic 'decide' proved that the proposition"),
        ]
        for tid, cat, desc, code, rx in py_muts:
            rc, out = run_cmd([sys.executable, "-I", "-O", "-c", code])
            ok = (rc != 0 and bool(re.search(rx, out)))
            all_ok = all_ok and ok
            msg = next((l for l in reversed(out.splitlines()) if l.strip()), "")
            rows.append((tid, cat, desc, rc, msg, -1, "N/A", "REJECTED (OK)" if ok else "UNEXPECTED!"))

        # Lean 4 kernel & Lean 4 + Mathlib traps (L3, L7, L9, LM1, LM2)
        lean_traps = [
            ("L3_lean_kernel_box27", "Arithmetic-Soundness", "Lean kernel rejects Metric box 27 v0[1]=51/50", LEAN_KERNEL,
             "import TspPhase3.Stage4A_Certs\nopen TspPhase3\ndef badBox27Check : Bool := match boxes105.drop 27 with | [] => false | b :: _ => checkOneBox105 { b with v0 := (b.v0.1, Q.pos 51 49, b.v0.2.2.1, b.v0.2.2.2) }\ntheorem trap_bad_box27 : badBox27Check = true := by decide\n",
             r"tactic 'decide' proved that the proposition"),
            ("L7_lean_kernel_atsp5", "Arithmetic-Soundness", "Lean kernel rejects ATSP interval 5 U=50/1", LEAN_KERNEL,
             "import TspPhase3.Stage4A_Certs\nopen TspPhase3\ndef badAtspInt5 : Bool := match intervals66.drop 5 with | [] => false | it :: _ => checkOneIv66 { it with u := Q.pos 50 0 }\ntheorem trap_bad_atsp5 : badAtspInt5 = true := by decide\n",
             r"tactic 'decide' proved that the proposition"),
            ("L9_lean_kernel_log_range", "Arithmetic-Soundness", "Lean kernel rejects out-of-range weights 2^100 (rangeControl)", LEAN_KERNEL,
             "import TspPhase3.Stage4A_Certs\nopen TspPhase3\nset_option exponentiation.threshold 4096\ndef uVec : Q × Q × Q × Q := (Q.ofNat 1, Q.ofNat 1, Q.ofNat 1, Q.ofNat 1)\ndef bigW : Q := Q.ofNat (2 ^ 100)\ndef rangeCtrl : BoxCert105 := { boxes105[0] with e := Q.pos 1 1, c := Q.ofNat 1, ua0 := bigW, ub0 := bigW, ua1 := bigW, ub1 := bigW, v0 := uVec, v1 := uVec }\ntheorem trap_range_ctrl : checkOneBox105 rangeCtrl = true := by decide\n",
             r"tactic 'decide' proved that the proposition"),
            ("LM1_lean_mathlib_lnrange", "Arithmetic-Soundness", "Lean Mathlib rejects lnRatioChecked (2^400) 1 = some fi", LEAN_MATHLIB,
             "import MathForgeTsp.RealLogBridge\nopen MathForgeTsp\nset_option exponentiation.threshold 4096\ntheorem trap_ln_oom : (lnRatioChecked (2 ^ 400) 1).isSome = true := by decide\n",
             r"tactic 'decide' proved that the proposition"),
            ("LM2_lean_mathlib_graphic_adm", "Arithmetic-Soundness", "Lean Mathlib rejects (0,2,0) via admissible_triples_iff", LEAN_MATHLIB,
             "import MathForgeTsp.GraphicLift\nopen MathForgeTsp\ntheorem trap_bad_triple : isAdmissibleTriple 0 2 0 := by rw [admissible_triples_iff]; decide\n",
             r"tactic 'decide' proved that the proposition"),
        ]
        for tid, cat, desc, ldir, lsrc, rx in lean_traps:
            rc, out = run_cmd(["lake", "env", "lean", "--stdin"], cwd=ldir, stdin_text=lsrc)
            ok = (rc != 0 and bool(re.search(rx, out)))
            all_ok = all_ok and ok
            msg = next((l for l in out.splitlines() if re.search(rx, l)), out.splitlines()[-1] if out.splitlines() else "")
            rows.append((tid, cat, desc, rc, msg, -1, "N/A", "REJECTED (OK)" if ok else "UNEXPECTED!"))

    lines = [
        "# TSP Bundle Negative Trap and Mutation Matrix (26 Traps + 2 Clean Controls)",
        "",
        f"**Overall Result:** `{'ALL 26 TRAPS REJECTED WITH EXPECTED DIAGNOSTICS + 2/2 CLEAN CONTROLS PASSED' if all_ok else 'FAILURE DETECTED'}`",
        "",
        "| Case | Trap Class | Mutation | Primary (`Python -I -O` / `Lean 4`) rc | Primary Diagnostic | Secondary (`Rust`) rc | Secondary Diagnostic | Verdict |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for tid, cat, desc, rc_py, py_msg, rc_rs, rs_msg, verdict in rows:
        rs_rc_str = "—" if rc_rs < 0 else f"`{rc_rs}`"
        lines.append(f"| `{tid}` | {cat} | {desc} | `{rc_py}` | `{py_msg.replace('|', '/')[:90]}` | {rs_rc_str} | `{rs_msg.replace('|', '/')[:90]}` | **{verdict}** |")

    report = "\n".join(lines) + "\n"
    if "--write-report" in sys.argv:
        out_md = REPO / "negative_traps" / "TSP_NEGATIVE_TRAP_REPORT.md"
        out_md.write_text(report, encoding="utf-8")
    print(report)
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
