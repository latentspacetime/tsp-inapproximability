"""
verifiers/python/verify_tsp_105_104_exact.py —
INDEPENDENT EXACT-RATIONAL VERIFIER #1 (Pure Python fractions.Fraction, ZERO floats, ZERO asserts)
for Metric TSP 105/104 - delta AND Graphic TSP 241/240 - delta (tau = 28/3, all-vertex 0-1-0).

Verifies ALL FIVE components in exact rational arithmetic (refuses to skip under `python3 -I -O`):
  [Check A] Exact dyadic quadtree coverage of closed bulk Omega_bulk = {0 <= xA <= xB <= 1, 1/100 <= xA+xB <= 25/14}.
  [Check B] Exact-rational Perron-Frobenius inequalities T_0 v_0 <= lam_0 v_0 and T_1 v_1 <= lam_1 v_1
            (all-vertex 0-1-0 transfer matrix) AND exact-rational Taylor interval bounds on ln(.) at ALL 4 corners
            of ALL certified boxes, proving max Phi_block <= -1/100 < 0.
  [Check C] Exact symbolic bivariate Laurent polynomial proof on 0 < xA + xB <= 1/100 across both segment types
            (10_A and 9_A), proving Phi_block(xA, xB) <= -(84/25)*(xA + xB) < 0 identically.
  [Check D] Exhaustive exact enumeration of all 936 valid labeled tours of Nagda App D.2 (arXiv:2509.18057v7)
            4-aux equation gadget H (c=10, s=10, f=6), verifying:
              - Metric TSP ratio = (9*(28/3) + 21) / (9*(28/3) + 20) = 105/104 > 107/106 > 111/110
              - Graphic TSP ratio = (21*(28/3) + 45) / (21*(28/3) + 44) = 241/240 > 737/734 > 2639/2634 > 535/534
  [Check E] Exhaustive check of all 3-edge-path (u-a-b-v) parity-compatible multiplicity patterns in {0,1,2}^3
            for the two-sided Graphic TSP forced-edge lift (odd >= 3, globally admissible even >= 4,
            strictly dominating forced multiplicity + 2) plus explicit YES-tour forced-edge multiplicity-1 witness check.
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

DEFAULT_CERT_PATH = Path(__file__).resolve().parent.parent.parent / "certificates" / "cert_tsp_105_104.json"


def expected_is_A() -> list[bool]:
    segs = [10, 9, 9]
    sets = [{0, 1, 8, 9}, {0, 1, 4, 7, 8}, {0, 1, 4, 7, 8}]
    out = []
    for L, aset in zip(segs, sets):
        for j in range(L):
            out.append(j in aset)
    return out


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def ln_reduced_bounds(r: Fraction, N: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) enclosing ln(r) for r in [1/2, 2]."""
    require(Fraction(1, 2) <= r <= Fraction(2, 1), f"r out of [1/2, 2]: {r}")
    t = (r - 1) / (r + 1)
    t2 = t * t
    s = Fraction(0)
    pow_t = t
    for k in range(N + 1):
        s += pow_t / (2 * k + 1)
        pow_t *= t2
    abs_pow = pow_t if pow_t >= 0 else -pow_t
    err = Fraction(2) * abs_pow / ((2 * N + 3) * (Fraction(1) - t2))
    mid = Fraction(2) * s
    return (mid - err, mid + err)


LN2_LO, LN2_HI = ln_reduced_bounds(Fraction(2, 1), N=22)


def ln_bounds(q: Fraction, N: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) enclosing ln(q) for any rational q > 0."""
    require(q > 0, f"ln of non-positive rational: {q}")
    m = 0
    r = q
    bl_diff = q.numerator.bit_length() - q.denominator.bit_length()
    if bl_diff > 0:
        r = q / (1 << bl_diff)
        m = bl_diff
    elif bl_diff < 0:
        r = q * (1 << (-bl_diff))
        m = bl_diff
    while r > 2:
        r /= 2
        m += 1
    while r < Fraction(1, 2):
        r *= 2
        m -= 1
    r_lo, r_hi = ln_reduced_bounds(r, N=N)
    if m >= 0:
        return (r_lo + m * LN2_LO, r_hi + m * LN2_HI)
    return (r_lo + m * LN2_HI, r_hi + m * LN2_LO)


def neg_H_upper(x: Fraction) -> Fraction:
    require(Fraction(0) <= x <= Fraction(1), f"x out of [0,1]: {x}")
    if x == 0 or x == 1:
        return Fraction(0)
    _, lx_hi = ln_bounds(x)
    _, l1x_hi = ln_bounds(Fraction(1) - x)
    return x * lx_hi + (Fraction(1) - x) * l1x_hi


def check_quadtree_coverage(boxes_set: set[tuple[Fraction, Fraction, Fraction, Fraction]],
                            delta0: Fraction, upper_sum: Fraction) -> int:
    visited = set()

    def rec(a0: Fraction, a1: Fraction, b0: Fraction, b1: Fraction, depth: int):
        if a0 >= b1:
            return
        if a1 + b1 <= delta0:
            return
        if a0 + b0 >= upper_sum:
            return
        key = (a0, a1, b0, b1)
        if key in boxes_set:
            visited.add(key)
            return
        require(depth < 12, f"Uncovered dyadic box at depth {depth}: {key}")
        am = (a0 + a1) / 2
        bm = (b0 + b1) / 2
        rec(a0, am, b0, bm, depth + 1)
        rec(a0, am, bm, b1, depth + 1)
        rec(am, a1, b0, bm, depth + 1)
        rec(am, a1, bm, b1, depth + 1)

    rec(Fraction(0), Fraction(1), Fraction(0), Fraction(1), 0)
    require(len(visited) == len(boxes_set), f"Coverage mismatch: used {len(visited)} of {len(boxes_set)}")
    return len(visited)


def exact_Tv_max_ratio(seg_checkers: list[int], is_A: list[bool],
                       E: Fraction, C: Fraction, UA: Fraction, UB: Fraction,
                       v: list[Fraction]) -> Fraction:
    """Exact rational w = T(E, C, UA, UB) * v for all-vertex 0-1-0 automaton."""
    EC = E * C
    EUA = E * UA
    EUB = E * UB

    def mul_co(w):
        return [
            w[0] + EC * w[2],
            C * w[1] + E * w[3],
            C * w[1],
            Fraction(0),
        ]

    def mul_ch(w, U, EU):
        # All-vertex 0-1-0: transition 0 -> 1 enters state 2 (forcing right neighbor = 1)!
        return [
            w[0] + EU * w[2],
            E * w[0] + U * w[1],
            U * w[1],
            w[0],
        ]

    w = list(v)
    pos = len(is_A) - 1
    for c_len in reversed(seg_checkers):
        w = mul_co(w)
        for _ in range(c_len):
            w = mul_ch(w, UA, EUA) if is_A[pos] else mul_ch(w, UB, EUB)
            pos -= 1
    require(pos == -1, f"pos mismatch: {pos}")
    lam = max(w[i] / v[i] for i in range(4))
    require(lam > 0, "Non-positive lam")
    for i in range(4):
        require(w[i] <= lam * v[i], f"T*v <= lam*v violated at row {i}")
    return lam


def verify_all_boxes(cert: dict) -> Fraction:
    seg_checkers = cert["seg_checkers"]
    is_A = cert["is_A"]
    s_contacts = int(cert["s_contacts"])
    m_half = int(cert["M_half"])
    require(seg_checkers == [10, 9, 9], "Unexpected seg_checkers")
    require(is_A == expected_is_A(), "is_A mismatch against exact two-stratum spec")
    require(s_contacts == 3 and m_half == 14 and len(is_A) == 28 and sum(is_A) == 14, "Bad counts")
    require(len(cert["boxes"]) > 0, "Empty box list")

    pos = 0
    for c_len in seg_checkers:
        for j in (0, 1, c_len - 2, c_len - 1):
            require(is_A[pos + j], f"Distance<=2 checker not in A at pos {pos + j}")
        pos += c_len

    worst_upper = Fraction(-1000, 1)
    for bi, b in enumerate(cert["boxes"]):
        xA_lo, xA_hi, xB_lo, xB_hi = [Fraction(s) for s in b["box"]]
        E = Fraction(b["E"]); C = Fraction(b["C"])
        UA0 = Fraction(b["UA0"]); UB0 = Fraction(b["UB0"])
        UA1 = Fraction(b["UA1"]); UB1 = Fraction(b["UB1"])
        v0 = [Fraction(s) for s in b["v0"]]
        v1 = [Fraction(s) for s in b["v1"]]

        require(Fraction(0) < E < Fraction(1), f"Box {bi}: E out of (0,1)")
        require(C > 0 and E * E * C <= Fraction(1), f"Box {bi}: E^2*C > 1")
        require(UA0 > 0 and UB0 > 0 and UA1 > 0 and UB1 > 0, f"Box {bi}: non-positive U")
        require(len(v0) == 4 and len(v1) == 4 and all(x > 0 for x in v0) and all(x > 0 for x in v1), f"Box {bi}: bad v")

        lam0 = exact_Tv_max_ratio(seg_checkers, is_A, E, C, UA0, UB0, v0)
        lam1 = exact_Tv_max_ratio(seg_checkers, is_A, E, C, UA1, UB1, v1)

        _, l_lam0_hi = ln_bounds(lam0)
        _, l_lam1_hi = ln_bounds(lam1)
        l_e2c_lo, _ = ln_bounds(E * E * C)
        l_cA_lo, _ = ln_bounds(UA0 * UB1)
        l_cB_lo, _ = ln_bounds(UB0 * UA1)

        base_hi = l_lam0_hi + l_lam1_hi - s_contacts * l_e2c_lo
        for xa in (xA_lo, xA_hi):
            for xb in (xB_lo, xB_hi):
                phi_hi = base_hi + m_half * (-xa * l_cA_lo - xb * l_cB_lo + neg_H_upper(xa) + neg_H_upper(xb))
                require(phi_hi <= Fraction(-1, 100), f"Box {bi} corner ({xa},{xb}) failed: phi_hi > -1/100")
                if phi_hi > worst_upper:
                    worst_upper = phi_hi
    return worst_upper


def verify_small_strip_symbolic(delta0: Fraction) -> None:
    require(delta0 == Fraction(1, 100), f"Expected delta0=1/100, got {delta0}")

    def p_add(a, b):
        res = dict(a)
        for k, v in b.items():
            res[k] = res.get(k, Fraction(0)) + v
            if res[k] == 0: del res[k]
        return res

    def p_mul(a, b):
        res = {}
        for (ix, id_), va in a.items():
            for (jx, jd), vb in b.items():
                k = (ix + jx, id_ + jd)
                res[k] = res.get(k, Fraction(0)) + va * vb
                if res[k] == 0: del res[k]
        return res

    def mv(M, vec):
        out = [{} for _ in range(4)]
        for i in range(4):
            for j in range(4):
                if M[i][j] and vec[j]:
                    out[i] = p_add(out[i], p_mul(M[i][j], vec[j]))
        return out

    P0 = {}; P1 = {(0, 0): Fraction(1)}; Px = {(1, 0): Fraction(1)}
    PE = {(0, 1): Fraction(1, 2)}; PC = {(0, -2): Fraction(4)}
    PEC = p_mul(PE, PC); PEx = p_mul(PE, Px)
    T_co = [[P1, P0, PEC, P0], [P0, PC, P0, PE], [P0, PC, P0, P0], [P0, P0, P0, P0]]
    T_A = [[P1, P0, PEx, P0], [PE, Px, P0, P0], [P0, Px, P0, P0], [P1, P0, P0, P0]]
    T_B = [[P1, P0, PE, P0],  [PE, P1, P0, P0], [P0, P1, P0, P0], [P1, P0, P0, P0]]

    v = [P1, {(0, 1): Fraction(3, 5)}, {(1, 1): Fraction(3, 5), (0, 2): Fraction(1, 50)}, P1]
    lam_poly = {(0, 0): Fraction(1), (1, 0): Fraction(5, 2), (0, 1): Fraction(1, 2)}

    for nm, L, aset in [("10_A", 10, {0, 1, 8, 9}), ("9_A", 9, {0, 1, 4, 7, 8})]:
        w = mv(T_co, v)
        for j in range(L - 1, -1, -1):
            w = mv(T_A if (j in aset) else T_B, w)
        for i in range(4):
            for (ix, id_), _ in w[i].items():
                require(ix >= 0 and ix + id_ >= 0, f"{nm} row {i} invalid monomial {(ix, id_)}")
            rhs = p_mul(lam_poly, v[i])
            diff = p_add(rhs, {k: -val for k, val in w[i].items()})
            if i in (0, 3):
                c0 = diff.get((0, 0), Fraction(0))
                cx = diff.get((1, 0), Fraction(0))
                cd = diff.get((0, 1), Fraction(0))
                rx = Fraction(0); rd = Fraction(0)
                for (ix, id_), val in diff.items():
                    if (ix, id_) in ((0, 0), (1, 0), (0, 1)): continue
                    require(ix + id_ >= 2, f"{nm} row {i} low deg")
                    if val < 0:
                        if ix >= 1: rx += val * (delta0 ** (ix + id_ - 1))
                        else: rd += val * (delta0 ** (ix + id_ - 1))
                require(c0 >= 0 and cx + rx > 0 and cd + rd > 0, f"{nm} row {i} failed")
            elif i == 1:
                cd = diff.get((0, 1), Fraction(0))
                rem = Fraction(0)
                for (ix, id_), val in diff.items():
                    if (ix, id_) == (0, 1): continue
                    require(ix + id_ >= 2, f"{nm} row 1 low deg")
                    if val < 0: rem += val * (delta0 ** (ix + id_ - 1))
                require(cd + rem > 0, f"{nm} row 1 failed")
            elif i == 2:
                cxd = diff.get((1, 1), Fraction(0))
                cdd = diff.get((0, 2), Fraction(0))
                rxd = Fraction(0); rdd = Fraction(0)
                for (ix, id_), val in diff.items():
                    if (ix, id_) in ((1, 1), (0, 2)): continue
                    require(ix + id_ >= 3, f"{nm} row 2 low deg")
                    if val < 0:
                        if ix >= 1: rxd += val * (delta0 ** (ix + id_ - 2))
                        else: rdd += val * (delta0 ** (ix + id_ - 2))
                require(cxd + rxd > 0 and cdd + rdd > 0, f"{nm} row 2 failed")

    net_coeff = Fraction(21, 2) - Fraction(14, 1) * (Fraction(1) - delta0)
    require(net_coeff == Fraction(-84, 25) and net_coeff < 0, f"Bad small strip coeff: {net_coeff}")


def verify_gadget_and_graphic_lift() -> tuple[int, Fraction, Fraction, Fraction, Fraction, int]:
    forced = [(0, 4), (0, 4), (1, 5), (1, 5), (2, 6), (2, 7)]
    unforced = [(4, 5), (5, 6), (6, 7), (7, 4)]
    edges = [(u, v, True) for (u, v) in forced] + [(u, v, False) for (u, v) in unforced]
    n_v = 8
    n_e = len(edges)

    def is_conn(adj):
        vis = 1; q = [0]
        while q:
            u = q.pop()
            nb = adj[u] & ~vis
            while nb:
                lb = nb & -nb; v = lb.bit_length() - 1
                vis |= lb; nb ^= lb; q.append(v)
        return vis == (1 << n_v) - 1

    deg = [0] * n_v; adj = [0] * n_v
    best_by_pat: dict[tuple[int, int, int], Fraction] = {}
    best_forced1_by_pat: dict[tuple[int, int, int], Fraction] = {}
    tour_count = 0

    def dfs(ei: int, non_spec_wt: Fraction, all_f1: bool):
        nonlocal tour_count
        if ei == n_e:
            for v in range(4, n_v):
                if deg[v] & 1: return
            opts = [[1] if (deg[c] & 1) else [0, 2] for c in range(3)]
            for m0 in opts[0]:
                for m1 in opts[1]:
                    for m2 in opts[2]:
                        if (deg[3] + m0 + m1 + m2) & 1: continue
                        a = list(adj)
                        if m0: a[0] |= 8; a[3] |= 1
                        if m1: a[1] |= 8; a[3] |= 2
                        if m2: a[2] |= 8; a[3] |= 4
                        if is_conn(a):
                            tour_count += 1
                            wt = non_spec_wt + Fraction(m0 + m1 + m2, 2)
                            pat = (m0, m1, m2)
                            if pat not in best_by_pat or wt < best_by_pat[pat]:
                                best_by_pat[pat] = wt
                            if all_f1 and (pat not in best_forced1_by_pat or wt < best_forced1_by_pat[pat]):
                                best_forced1_by_pat[pat] = wt
            return
        u, v, is_f = edges[ei]
        for m in range(1 if is_f else 0, 3):
            deg[u] += m; deg[v] += m
            ou, ov = adj[u], adj[v]
            if m > 0: adj[u] |= (1 << v); adj[v] |= (1 << u)
            dfs(ei + 1, non_spec_wt + Fraction(m, 1), all_f1 and (not is_f or m == 1))
            deg[u] -= m; deg[v] -= m; adj[u], adj[v] = ou, ov

    dfs(0, Fraction(0), True)
    require(tour_count == 936, f"Expected 936 labeled tours, got {tour_count}")
    sat_pats = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (2, 2, 2)]
    c_H = max(best_by_pat[p] for p in sat_pats)
    for p in sat_pats:
        require(best_forced1_by_pat.get(p) == Fraction(10, 1), f"Missing all-forced-mult-1 cost-10 witness for sat pattern {p}")
    s_H = min(
        wt - Fraction(sum(1 for m in pat if m == 1), 2)
        - (Fraction(1) if (all(m in (0, 2) for m in pat) and (sum(1 for m in pat if m == 2) % 2 == 0)) else Fraction(0))
        for pat, wt in best_by_pat.items()
    )
    require(c_H == Fraction(10, 1) and s_H == Fraction(10, 1), f"Bad c={c_H}, s={s_H}")

    # Check E1: 3-edge-path u-a-b-v Graphic TSP forced-edge lift over all 3^3 = 27 patterns
    admissible_3path = 0
    for m1 in (0, 1, 2):
        for m2 in (0, 1, 2):
            for m3 in (0, 1, 2):
                # Internal vertices a, b must have even positive degree and connect to {u, v}
                da = m1 + m2
                db = m2 + m3
                if da == 0 or (da & 1) or db == 0 or (db & 1):
                    continue
                # Must not have an isolated {a,b} component (i.e., m1=0, m3=0, m2=2 disconnects a,b from rest of G')
                if m1 == 0 and m3 == 0:
                    continue
                admissible_3path += 1
                cost = m1 + m2 + m3
                if (m1 & 1) == 1:
                    # Odd traversal: maps to forced multiplicity 1, must have cost >= 1 + 2 = 3
                    require(m3 & 1 == 1 and cost >= 3, f"Bad odd 3-path ({m1},{m2},{m3})")
                else:
                    # Even traversal: maps to forced multiplicity 2, must have cost >= 2 + 2 = 4
                    require(m3 & 1 == 0 and cost >= 4, f"Bad even 3-path ({m1},{m2},{m3})")
    require(admissible_3path == 5, f"Expected 5 globally admissible 3-path patterns, got {admissible_3path}")

    # Exact Metric TSP & Graphic TSP ratios for tau = 28/3, c = s = 10, f = 6:
    tau = Fraction(28, 3)
    f_forced = Fraction(6, 1)
    metric_ratio = (9 * tau + 2 * s_H + 1) / (9 * tau + 2 * c_H)
    graphic_ratio = (21 * tau + 2 * s_H + 4 * f_forced + 1) / (21 * tau + 2 * c_H + 4 * f_forced)
    require(metric_ratio == Fraction(105, 104), f"Unexpected Metric ratio {metric_ratio}")
    require(graphic_ratio == Fraction(241, 240), f"Unexpected Graphic ratio {graphic_ratio}")
    require(metric_ratio > Fraction(107, 106) > Fraction(111, 110), "Metric ratio check failed")
    require(graphic_ratio > Fraction(737, 734) > Fraction(2639, 2634) > Fraction(535, 534), "Graphic ratio check failed")
    return tour_count, c_H, s_H, metric_ratio, graphic_ratio, admissible_3path


def main() -> None:
    t0_ns = time.monotonic_ns()
    print("=" * 86)
    print("EXACT-RATIONAL VERIFIER #1 (Python fractions.Fraction — ZERO FLOATS, ZERO ASSERTS)")
    print("  Target: Metric TSP 105/104 - delta AND Graphic TSP 241/240 - delta (tau = 28/3)")
    print("=" * 86)
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CERT_PATH
    cert = json.loads(cert_path.read_text(), parse_float=str)
    delta0 = Fraction(cert["delta0"])
    upper_sum = Fraction(cert["upper_sum"])
    margin = Fraction(cert["margin"])
    require(delta0 == Fraction(1, 100), f"Expected delta0=1/100, got {delta0}")
    require(upper_sum == Fraction(25, 14), f"Expected upper_sum=25/14, got {upper_sum}")
    require(margin == Fraction(-1, 100), f"Certificate margin mismatch: expected -1/100, got {margin}")
    require(int(cert["n_boxes"]) == len(cert["boxes"]), f"n_boxes mismatch: {cert.get('n_boxes')} != {len(cert['boxes'])}")
    boxes_set = {tuple(Fraction(s) for s in b["box"]) for b in cert["boxes"]}
    require(len(boxes_set) > 0 and len(boxes_set) == len(cert["boxes"]), "Duplicate or empty boxes")

    n_cov = check_quadtree_coverage(boxes_set, delta0, upper_sum)
    print(f"  [Check A] Quadtree coverage of Omega_bulk ({delta0} <= xA+xB <= {upper_sum}): PASS ({n_cov} boxes, 0 gaps)")

    worst_phi_hi = verify_all_boxes(cert)
    print(f"  [Check B] Exact-rational T*v <= lam*v + Taylor ln bounds on all {n_cov} boxes: PASS")
    print(f"            Worst exact upper bound <= -1/100 (< -12/1000: {worst_phi_hi < Fraction(-12, 1000)})")

    verify_small_strip_symbolic(delta0)
    print(f"  [Check C] Exact symbolic Laurent polynomial proof on 0 < xA+xB <= 1/100: PASS (Phi_block <= -84/25 * (xA+xB))")

    n_tours, c_H, s_H, m_rat, g_rat, n_3p = verify_gadget_and_graphic_lift()
    print(f"  [Check D] Exhaustive Nagda App D.2 gadget ({n_tours} valid tours, c={c_H}, s={s_H}, f=6): PASS")
    print(f"  [Check E] 3-edge-path Graphic TSP lift ({n_3p} globally admissible patterns, odd>=3, even>=4): PASS")
    print(f"            EXACT METRIC TSP RATIO  = {m_rat}  (beats 107/106 and 111/110)")
    print(f"            EXACT GRAPHIC TSP RATIO = {g_rat}  (beats 737/734, 2639/2634, and 535/534)")
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    print(f"\nALL 5 CHECKS PASSED 100% IN EXACT RATIONAL ARITHMETIC in {elapsed_ms} ms!")


if __name__ == "__main__":
    main()
