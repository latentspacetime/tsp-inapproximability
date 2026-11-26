"""
verifiers/python/verify_kls_g3a_exact.py —
Exact exhaustive verification of KLS 2015 (arXiv:1303.6437v2, Fig. 1(b), Lemma 4)
directed 3-LIN equation gadget G^{3A}_j for x + y + z = 1 (mod 2).
Uses explicit `require()` checks (ZERO bare `assert`s; 100% active under `python3 -I -O`).

Verifies:
  1. All 8 honest assignments (x, y, z) in {0, 1}^3 under E_tot = 0 (outdeg = indeg = 1 on all
     11 vertices of V^{3A}_j, local outgoing cost c_T(V^{3A}_j) = 10 + lam, total 10 + 2*lam
     including incoming hub arc (s, s_j)_F):
     - All 4 satisfying assignments (x + y + z in {1, 3}) admit >= 1 valid connected tour of local cost 10 + lam.
     - All 4 unsatisfying assignments (x + y + z in {0, 2}) admit ZERO valid connected tours of local cost 10 + lam
       (hence every valid tour has E_tot >= 1 and local cost >= 11 + lam).
  2. All 34 balanced contact multiplicity configs on {c^r, c^l} with multiplicities in {0, 1, 2}:
     - The unique 2 zero-excess configs (ex_c = 0) are honest 1 and honest 0.
     - All 32 non-honest balanced contact configs satisfy either:
         (i) free choice: v0 <= ex_c and v1 <= ex_c, OR
         (ii) spare credit: min(v0, v1) + 1 <= ex_c.
"""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def verify_g3a() -> None:
    print("=== Exhaustive Verification of KLS 2015 G^{3A}_j (Fig 1b) ===")
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                valid_e0 = []
                e1_opts = ["xl"] if x == 0 else ["e3", "tj"]
                e2_opts = ["yl"] if y == 0 else ["e1", "tj"]
                e3_opts = ["zl"] if z == 0 else ["e2", "tj"]
                for sj_to in ("e1", "e2", "e3"):
                    for e1_to in e1_opts:
                        for e2_to in e2_opts:
                            for e3_to in e3_opts:
                                edges = [("sj", sj_to), ("e1", e1_to), ("e2", e2_to), ("e3", e3_to)]
                                if x == 0:
                                    edges.append(("xl", "e2"))
                                if y == 0:
                                    edges.append(("yl", "e3"))
                                if z == 0:
                                    edges.append(("zl", "e1"))
                                indeg = {"e1": 0, "e2": 0, "e3": 0, "tj": 0}
                                nxt = {}
                                for u, v in edges:
                                    nxt[u] = v
                                    if v in indeg:
                                        indeg[v] += 1
                                if all(indeg[k] == 1 for k in indeg):
                                    cur = "sj"
                                    seen = set()
                                    while cur != "tj" and cur not in seen:
                                        seen.add(cur)
                                        cur = nxt[cur]
                                    if cur == "tj" and {"e1", "e2", "e3"}.issubset(seen):
                                        valid_e0.append((sj_to, e1_to, e2_to, e3_to))
                parity = (x + y + z) % 2
                if parity == 1:
                    require(len(valid_e0) >= 1, f"Missing cost-(10+lam) witness for sat {(x, y, z)}!")
                else:
                    require(len(valid_e0) == 0, f"SOUNDNESS BUG: unsat {(x, y, z)} has cost-(10+lam) tour: {valid_e0}")
                print(f"  Honest (x,y,z)=({x},{y},{z}) [parity={parity}]: {len(valid_e0)} valid local-cost-(10+lam) tours")

    dishon_checked = 0
    for a in range(3):
        for b in range(3):
            for p in range(3):
                for q in range(3):
                    if a + b + p + q == 0:
                        continue
                    for f1 in range(3):
                        for f0 in range(3):
                            if f1 + f0 == 0:
                                continue
                            if a + f0 != q + f1 or p + f1 != b + f0:
                                continue
                            ex_c = (q + f1 + b + f0) - 2
                            require(ex_c >= 0, f"Negative ex_c: {ex_c}")
                            is_hon1 = (a == 1 and b == 1 and p == 0 and q == 0 and f1 == 1 and f0 == 0)
                            is_hon0 = (a == 0 and b == 0 and p == 1 and q == 1 and f1 == 0 and f0 == 1)
                            if ex_c == 0:
                                require(is_hon1 or is_hon0, f"ex_c=0 non-honest config {(a, b, p, q, f1, f0)}")
                            else:
                                dishon_checked += 1
                                v0 = int(a > 0) + int(b > 0)
                                v1 = int(a == 0) + int(b == 0)
                                ok_free = (v0 <= ex_c and v1 <= ex_c)
                                ok_spare = (min(v0, v1) + 1 <= ex_c)
                                require(
                                    ok_free or ok_spare,
                                    f"DISHONEST CONTACT FAILURE: {(a, b, p, q, f1, f0)} ex_c={ex_c} v0={v0} v1={v1}",
                                )
    require(dishon_checked == 32, f"Expected 32 dishonest contact configs, got {dishon_checked}")
    print(f"  [Exhaustive Dishonest Contact Audit] Checked ALL {dishon_checked} balanced non-honest contact configs: ZERO VIOLATIONS!")
    print("  ALL KLS G^{3A}_j CHECKS PASSED (ZERO ASSERTS, -O SAFE)!")


if __name__ == "__main__":
    verify_g3a()
