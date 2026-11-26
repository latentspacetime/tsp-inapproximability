# Statement Fidelity Ledger — TSP Inapproximability Bundle

**Generated:** 2026-11-25 16:08 PST  
**Purpose:** Side-by-side comparison of exported Lean 4 theorem signatures and core definitions in `lean_mathlib/` (`MathForgeTsp`) and `lean_kernel/` (`TspPhase3`) against the exact statements and quantifiers in `paper/proof_body.tex`. Mandatory audit item for Gate 4.

## 1. Core Definitions Alignment

| Mathematical Concept | Manuscript Location (`paper/proof_body.tex`) | Lean 4 Definition | Exact Fidelity Notes |
| --- | --- | --- | --- |
| Binary negative entropy `-H(x)` | Sec. 2.2 (`Phi_block`), Sec. 4 (`Phi`) | `MathForgeTsp.negBinEntropy (t : ℝ) : ℝ := t * Real.log t + (1 - t) * Real.log (1 - t)` | Exact match (`0 * Real.log 0 = 0` in Mathlib since `Real.log 0 = 0`). |
| `4x4` transfer matrices `T_ch(E, U)`, `T_co(E, C)` | Sec. 2.2 displayed matrices | `MathForgeTsp.T_ch (E U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ`, `MathForgeTsp.T_co (E C : ℝ)` | Exact entry-for-entry match with `paper/proof_body.tex`, `verify_tsp_105_104_exact.py`, `verify_tsp_105_104.rs`, and `lean_kernel/Stage4A_Certs.lean`. |
| Super-block `T_metric` (`[10,9,9]`) & `T_atsp` (`[5]`) | Sec. 2.1–2.2, Sec. 4 | `MathForgeTsp.T_metric_superblock`, `MathForgeTsp.T_atsp_block` | Exact `seg10A` (`{0,1,8,9}`), `seg9A` (`{0,1,4,7,8}`), and `5`-checker ATSP block. |
| Exponent functions `Phi_block(x_A, x_B)`, `Phi_atsp(x)` | Sec. 2.2 (`Phi_block`), Sec. 4 (`Phi`) | `MathForgeTsp.Phi_block`, `MathForgeTsp.Phi_atsp` | Exact algebraic match (constant-parameter convex functions of `(x_A, x_B)` and `x`). |
| Bi-cycle graph `(V_0, V_1, C, Ch, pi)` & cut `S` | Sec. 2.1, Lemma 2.1, Thm 4.1 | `MathForgeTsp.BiCycleGraph L` on `Bool × ZMod L` with `Finset` cuts `S` | Concrete finite graph with contact indicator `isContact` and matching involution `pi`. |
| 3-edge-path subdivision graph `G'` | Sec. 3 (`Theorem 1.1(3)`) | `MathForgeTsp.subdivGraph (G : ForcedMultigraph V Ef) : SimpleGraph (SubdivVert V Ef)` | Exact simple unweighted graph with disjoint internal vertices `midA e`, `midB e` per forced edge `e : Ef`. |
| Vertex-duplication metric on `V ∪ {t}` | Sec. 3 (`Corollary 3.3`) | `MathForgeTsp.dupDist` / `dupMetricSpace` on `Option V` (`none` = terminal `t`) | Exact match for `0 < eta <= 2 * min_{u ≠ v} d(v, u)` and `|V| >= 2`; orientation of cycle fixes unique `v`-to-`t` path (`HamCycle V v ≃ HamPath V v`), giving 2-to-1 undirected correspondence for `|V| >= 3`. |

## 2. Exported Theorem Side-by-Side Comparison

| Manuscript Claim | Manuscript Quantifiers | Exported Lean 4 Theorem Signature | Fidelity Verdict |
| --- | --- | --- | --- |
| Taylor log enclosure (`lnReduced`, `LN2_I`, `lnRatio`, `lnRatioChecked`) | `num/den > 0` reduced via `reduceToUnit` with explicit `[1/2, 2]` check | `lnReduced_sound`, `ln2_sound`, `lnRatio_sound`, `lnRatioChecked_sound` | **Exact match** (`lnRatioChecked_sound` is unconditional whenever `lnRatioChecked num den = some fi`; `checkOneBox105` and `checkOneIv66` reject out-of-range log calls). |
| `-H(x)` and `-x * val` outward bounds | `x in [0, 1]`, `val : Int` | `negHUpper_sound`, `mulNegXUpper_sound` | **Scoped match:** `negHUpper_sound` takes explicit range hypotheses `hlandX` and `hland1X` that `reduceToUnit` lands in `[1/2, 2]` for `x` and `1 - x`; `negHUpperChecked` enforces both ranges directly inside `checkOneBox105` and `checkOneIv66`. |
| Exponential lower bounds | `∀ u ≥ 0`: `e^u ≥ u^5/120`, `e^u ≥ u^3/6` | `exp_ge_pow5_div_120`, `exp_ge_pow3_div_6` | **Exact match.** |
| Binomial entropy lower bound | `∀ N ≥ 1, 0 ≤ a ≤ N`: `e^{N H(a/N)}/(N+1) ≤ C(N, a)` | `binom_entropy_lower_bound (N a : Nat) (hN : 1 ≤ N) (ha : a ≤ N)` | **Exact match** (both endpoints `a = 0` and `a = N` proved). |
| Real trace bound `Tr(T^K) ≤ 4 λ^K` | `T ≥ 0, T ≤ T_hi, v > 0, T_hi v ≤ λ v` | `pf_trace_le_real`, `pf_trace_metric_superblock`, `pf_trace_atsp_block` | **Exact match.** |
| Box & interval convexity sufficiency | `Phi ≤ -1/100` at corners ⇒ on full closed box/interval | `phi_block_convex_box`, `phi_atsp_convex_interval` | **Exact match.** |
| Split Laurent domination on `0 < d ≤ 1/100` | `0 ≤ x ≤ d ≤ 1/100`, `t = a + b` | `laurent_dom_a_ge_1{,_deg2,_deg3}`, `laurent_dom_a_eq_0`, `laurent_dom_row1` | **Exact match** (handles `a ≥ 1`, `a = 0` at `x = 0`, and row 1). |
| Metric & ATSP minimal-cut local pruning | Minimal `(Δ, |S∩C|, |S|)` has `δ_match = ∅`, no `0-1-0`/`1-0-1` contacts, no `0-1-0` checkers | `BiCycleGraph.metric_mincut_no_*` (6 thms), `BiCycleGraph.atsp_mincut_no_*` (6 thms) | **Scoped match:** concrete `1-0-1` contact theorems prove insertion strictly improves the linear deficit `Δ_lin`; at the half-contact boundary (`|S∩C| = 3K` / `K`), passing to `V \ S` and deleting the contact is `paper-only` (`Stage4B_Combinatorics.lean` proves scalar arithmetic `lemma21_no_101_contact_half`). |
| Deterministic corner algebra | `27/56 ε₁ ≤ x_A + x_B ≤ 25/14`; `ε₁/2 ≤ x ≤ 9/10` | `metric_corner_bounds`, `atsp_corner_bounds` | **Exact match** (takes the cycle-interval and complement counting inequalities as explicit hypotheses; those counting inequalities are justified in `paper/proof_body.tex`). |
| Uniform bijection probability | `Pr_π[π(A) = B] = 1 / C(N, a)` | `card_perm_image_eq`, `prob_perm_image_eq` | **Exact match.** |
| Graphic TSP 3-edge-path lift (algebraic/parity/cost) | Simple unweighted `G'`, 5 patterns, completeness `+2|E_f|+8ε₀nk`, forced multiplicities/endpoint parity/cost reduction `≥ 2|E_f|`, ratio `241/240` | `subdivGraph_*`, `admissible_triples_iff`, `projMult_sound`, `graphic_completeness_factor8`, `graphic_soundness_projection`, `graphic_tsp_ratio_exact` | **Scoped match:** `graphic_soundness_projection` proves forced multiplicities `∈ {1,2}`, endpoint degree parity, and cost reduction `≥ 2|E_f|`; global connected-tour/optimum bridging (`OPT_forced(G)`) is `paper-only` in `paper/proof_body.tex`. |
| Specified-endpoint Metric Path TSP | `|V| ≥ 2`, `0 < η ≤ 2 min d(v,u)` ⇒ metric + exact optimum equality | `dupMetricSpace`, `hamCycleEquivHamPath`, `hamPath_not_traverse_vt`, `hamCycleToPath_cost`, `path_tsp_cost_equiv` | **Scoped match:** Lean proves the rooted, oriented bijection `HamCycle V v ≃ HamPath V v` and exact optimum equality for `|V| ≥ 2`; the 2-element fibers after identifying undirected cycle reversals (`|V| ≥ 3`) are a paper consequence. |
| Finite Stage 4A certificate bundles | 72 boxes + strip + 936 Nagda + 5 patterns + 10 ATSP intervals + 34/32/8 KLS | `TspPhase3.cert_bundle_105_104`, `cert_bundle_graphic_241_240`, `cert_bundle_atsp_66_65` | **Exact match** (verified zero axioms in `lean_kernel/`; JSON equality checked by `scripts/check_json_lean_eq.py`). |

## 3. Axiom Audit Summary
- `lean_kernel/` (`TspPhase3`): `cert_bundle_105_104`, `cert_bundle_graphic_241_240`, `cert_bundle_atsp_66_65` depend on **zero axioms**; Stage 4B lemmas depend only on `[propext, Classical.choice, Quot.sound]`.
- `lean_mathlib/` (`MathForgeTsp`, 62 exported theorems): zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom `axiom`/`opaque`; all theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
