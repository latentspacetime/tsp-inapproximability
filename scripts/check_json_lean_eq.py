#!/usr/bin/env python3
"""
scripts/check_json_lean_eq.py —
Mechanical named-field Lean-kernel equality verifier confirming that EVERY named rational
field embedded in `lean_kernel/TspPhase3/CertData105.lean` (72 BoxCert105 structs x 18 named
fields = 1,296 rationals) and `lean_kernel/TspPhase3/CertDataAtsp66.lean` (10 IvCert66
structs x 9 named fields = 90 rationals) equals its exact Fraction in
`certificates/cert_tsp_105_104.json` and `certificates/cert_atsp_66_65.json`.

Unlike positional regex scraping, this script synthesizes a Lean 4 theorem projecting EVERY
named struct field (`b.xaLo`, `b.xaHi`, `b.xbLo`, `b.xbHi`, `b.e`, `b.c`, `b.ua0`, `b.ub0`,
`b.ua1`, `b.ub1`, `b.v0.*`, `b.v1.*`, and `it.xLo`, `it.xHi`, `it.e`, `it.c`, `it.u`, `it.v.*`)
and checks exact equality directly inside Lean 4's kernel (`by decide`, zero axioms).
Swapping ANY two fields (such as `ua0` and `ub0`) causes Lean kernel verification to fail.
Uses explicit `require()` checks (zero bare `assert`s; `-I -O` safe).
"""
from __future__ import annotations

import json
import os
import subprocess
from fractions import Fraction
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"JSON==LEAN CHECK FAILED: {msg}")


def fmt_pair(q: Fraction) -> str:
    return f"({q.numerator}, {q.denominator})"


def build_lean_check_source(j105: dict, j66: dict) -> str:
    rows105: list[str] = []
    for b in j105["boxes"]:
        vals = (
            [Fraction(x) for x in b["box"]]
            + [Fraction(b[k]) for k in ("E", "C", "UA0", "UB0", "UA1", "UB1")]
            + [Fraction(x) for x in b["v0"]]
            + [Fraction(x) for x in b["v1"]]
        )
        require(len(vals) == 18, f"Expected 18 fields per Metric box, got {len(vals)}")
        rows105.append("  [" + ", ".join(fmt_pair(v) for v in vals) + "]")
    require(len(rows105) == 72, f"Expected 72 Metric boxes, got {len(rows105)}")

    rows66: list[str] = []
    for it in j66["intervals"]:
        vals = (
            [Fraction(x) for x in it["interval"]]
            + [Fraction(it[k]) for k in ("E", "C", "U")]
            + [Fraction(x) for x in it["v"]]
        )
        require(len(vals) == 9, f"Expected 9 fields per ATSP interval, got {len(vals)}")
        rows66.append("  [" + ", ".join(fmt_pair(v) for v in vals) + "]")
    require(len(rows66) == 10, f"Expected 10 ATSP intervals, got {len(rows66)}")

    return (
        "import TspPhase3.CertData105\n"
        "import TspPhase3.CertDataAtsp66\n"
        "open TspPhase3\n"
        "set_option maxRecDepth 100000\n"
        "set_option maxHeartbeats 5000000\n"
        "def rawFieldsBoxCert105 (b : BoxCert105) : List (Int × Nat) :=\n"
        "  [b.xaLo, b.xaHi, b.xbLo, b.xbHi, b.e, b.c, b.ua0, b.ub0, b.ua1, b.ub1,\n"
        "   b.v0.1, b.v0.2.1, b.v0.2.2.1, b.v0.2.2.2, b.v1.1, b.v1.2.1, b.v1.2.2.1, b.v1.2.2.2].map fun q => (q.num, q.den)\n"
        "theorem json_eq_lean_105 : boxes105.map rawFieldsBoxCert105 = [\n"
        + ",\n".join(rows105)
        + "\n] := by decide\n"
        "def rawFieldsIvCert66 (b : IvCert66) : List (Int × Nat) :=\n"
        "  [b.xLo, b.xHi, b.e, b.c, b.u, b.v.1, b.v.2.1, b.v.2.2.1, b.v.2.2.2].map fun q => (q.num, q.den)\n"
        "theorem json_eq_lean_66 : intervals66.map rawFieldsIvCert66 = [\n"
        + ",\n".join(rows66)
        + "\n] := by decide\n"
    )


def main() -> None:
    j105 = json.loads((REPO / "certificates/cert_tsp_105_104.json").read_text(encoding="utf-8"), parse_float=str)
    j66 = json.loads((REPO / "certificates/cert_atsp_66_65.json").read_text(encoding="utf-8"), parse_float=str)
    lean_src = build_lean_check_source(j105, j66)

    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan" / "bin") + ":" + env.get("PATH", "")
    lean_dir = REPO / "lean_kernel"
    # Ensure CertData oleans exist if run before lean_kernel build
    p = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(lean_dir),
        input=lean_src,
        env=env,
        capture_output=True,
        text=True,
    )
    if p.returncode != 0 and "unknown package" in (p.stdout + p.stderr).lower() or "object file" in (p.stdout + p.stderr).lower():
        subprocess.run(["lake", "build", "TspPhase3.CertData105", "TspPhase3.CertDataAtsp66"], cwd=str(lean_dir), env=env, check=True)
        p = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(lean_dir),
            input=lean_src,
            env=env,
            capture_output=True,
            text=True,
        )
    require(p.returncode == 0, f"Named-field Lean kernel check failed:\n{p.stdout}\n{p.stderr}")
    print("MECHANICAL NAMED-FIELD JSON==LEAN CHECK PASSED: 1296/1296 metric rationals and 90/90 ATSP rationals verified by Lean 4 kernel (`by decide`)!")


if __name__ == "__main__":
    main()
