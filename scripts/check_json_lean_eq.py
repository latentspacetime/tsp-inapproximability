#!/usr/bin/env python3
"""
scripts/check_json_lean_eq.py —
Mechanical bit-for-bit equality verifier confirming that EVERY rational literal embedded in
`lean_kernel/TspPhase3/CertData105.lean` (1,296 rationals across 72 boxes) and
`lean_kernel/TspPhase3/CertDataAtsp66.lean` (90 rationals across 10 intervals)
equals its corresponding exact Fraction in `certificates/cert_tsp_105_104.json`
and `certificates/cert_atsp_66_65.json`.
Uses explicit `require()` checks (zero bare `assert`s; `-I -O` safe).
"""
import json
import re
from fractions import Fraction
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"JSON==LEAN CHECK FAILED: {msg}")


def main() -> None:
    j105 = json.loads((REPO / "certificates/cert_tsp_105_104.json").read_text(), parse_float=str)
    l105 = (REPO / "lean_kernel/TspPhase3/CertData105.lean").read_text()
    q105 = [Fraction(int(n), int(d) + 1) for n, d in re.findall(r"Q\.pos \((-?\d+)\) \((\d+)\)", l105)]
    exp105: list[Fraction] = []
    for b in j105["boxes"]:
        exp105.extend(
            [Fraction(x) for x in b["box"]]
            + [Fraction(b[k]) for k in ("E", "C", "UA0", "UB0", "UA1", "UB1")]
            + [Fraction(x) for x in b["v0"]]
            + [Fraction(x) for x in b["v1"]]
        )
    require(len(q105) == 1296 and len(exp105) == 1296, f"Unexpected metric rational count: {len(q105)} vs {len(exp105)}")
    require(q105 == exp105, "Metric 105/104 JSON vs Lean rational mismatch")

    j66 = json.loads((REPO / "certificates/cert_atsp_66_65.json").read_text(), parse_float=str)
    l66 = (REPO / "lean_kernel/TspPhase3/CertDataAtsp66.lean").read_text()
    q66 = [Fraction(int(n), int(d) + 1) for n, d in re.findall(r"Q\.pos \((-?\d+)\) \((\d+)\)", l66)]
    exp66: list[Fraction] = []
    for it in j66["intervals"]:
        exp66.extend(
            [Fraction(x) for x in it["interval"]]
            + [Fraction(it[k]) for k in ("E", "C", "U")]
            + [Fraction(x) for x in it["v"]]
        )
    require(len(q66) == 90 and len(exp66) == 90, f"Unexpected ATSP rational count: {len(q66)} vs {len(exp66)}")
    require(q66 == exp66, "ATSP 66/65 JSON vs Lean rational mismatch")

    print("MECHANICAL JSON==LEAN CHECK PASSED: 1296/1296 metric rationals and 90/90 ATSP rationals match bit-for-bit!")


if __name__ == "__main__":
    main()
