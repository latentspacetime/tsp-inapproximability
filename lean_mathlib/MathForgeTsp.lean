/-
  MathForgeTsp.lean
  Root module for the Lean 4 + Mathlib (`v4.14.0`) semantic, analytic, and combinatorial
  bridge suite supporting the Math-Forge TSP inapproximability results:
    - RealLogBridge:        RatKernel ↔ Real.log / Real.exp soundness + binomial entropy lower bound
    - TransferMatrixBridge: 4×4 ℝ Perron-Frobenius trace bound, Metric [10,9,9] & ATSP [5] matrices,
                            convexity of Phi_block / Phi_atsp, split Laurent domination lemmas
    - PathTspCorollary:     3-line specified-endpoint Metric Path TSP vertex-duplication bijection
    - GraphMinimalCut:      concrete Finset bi-cycle pruning (Metric + ATSP), corner bounds,
                            exact uniform-bijection matching probability 1 / C(N, a)
    - GraphicLift:          3-edge-path simple unweighted subdivision graph, 5 admissible triples,
                            completeness lift (factor 8) and soundness projection

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/
import MathForgeTsp.RealLogBridge
import MathForgeTsp.TransferMatrixBridge
import MathForgeTsp.PathTspCorollary
import MathForgeTsp.GraphMinimalCut
import MathForgeTsp.GraphicLift

-- ============================================================================
-- AXIOM AUDIT FOR EVERY EXPORTED THEOREM
-- ============================================================================

-- RealLogBridge
#print axioms MathForgeTsp.mulDivCeil_sound
#print axioms MathForgeTsp.mulDivFloor_sound
#print axioms MathForgeTsp.ln2_enclosure_sound
#print axioms MathForgeTsp.lnReduced_sound
#print axioms MathForgeTsp.ln2_sound
#print axioms MathForgeTsp.lnRatio_sound
#print axioms MathForgeTsp.lnRatioChecked_sound
#print axioms MathForgeTsp.negHUpper_sound
#print axioms MathForgeTsp.mulNegXUpper_sound
#print axioms MathForgeTsp.exp_ge_pow5_div_120
#print axioms MathForgeTsp.exp_ge_pow3_div_6
#print axioms MathForgeTsp.binom_entropy_lower_bound

-- TransferMatrixBridge
#print axioms MathForgeTsp.pf_trace_le_real
#print axioms MathForgeTsp.T_ch_nonneg
#print axioms MathForgeTsp.T_co_nonneg
#print axioms MathForgeTsp.T_seg_nonneg
#print axioms MathForgeTsp.T_metric_superblock_nonneg
#print axioms MathForgeTsp.T_atsp_block_nonneg
#print axioms MathForgeTsp.pf_trace_metric_superblock
#print axioms MathForgeTsp.pf_trace_atsp_block
#print axioms MathForgeTsp.convexOn_negBinEntropy
#print axioms MathForgeTsp.phi_block_convex_box
#print axioms MathForgeTsp.phi_atsp_convex_interval
#print axioms MathForgeTsp.laurent_dom_a_ge_1
#print axioms MathForgeTsp.laurent_dom_a_ge_1_deg2
#print axioms MathForgeTsp.laurent_dom_a_ge_1_deg3
#print axioms MathForgeTsp.laurent_dom_a_eq_0
#print axioms MathForgeTsp.laurent_dom_row1

-- PathTspCorollary
#print axioms MathForgeTsp.dupDist_self
#print axioms MathForgeTsp.dupDist_comm
#print axioms MathForgeTsp.dupDist_nonneg
#print axioms MathForgeTsp.dupDist_eq_zero
#print axioms MathForgeTsp.dupDist_triangle
#print axioms MathForgeTsp.hamPath_not_traverse_vt
#print axioms MathForgeTsp.hamCycleToPath_cost
#print axioms MathForgeTsp.path_tsp_cost_equiv

-- GraphMinimalCut
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_matchCut_false
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_matchCut_true
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_010_contact
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_101_contact
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_010_checker_false
#print axioms MathForgeTsp.BiCycleGraph.metric_mincut_no_010_checker_true
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_matchCut_false
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_matchCut_true
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_010_contact
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_101_contact
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_010_checker_false
#print axioms MathForgeTsp.BiCycleGraph.atsp_mincut_no_010_checker_true
#print axioms MathForgeTsp.metric_corner_bounds
#print axioms MathForgeTsp.atsp_corner_bounds
#print axioms MathForgeTsp.card_perm_image_eq
#print axioms MathForgeTsp.prob_perm_image_eq

-- GraphicLift
#print axioms MathForgeTsp.subdivGraph_midA_neighbors
#print axioms MathForgeTsp.subdivGraph_midB_neighbors
#print axioms MathForgeTsp.subdivGraph_internal_disjoint
#print axioms MathForgeTsp.admissible_triples_iff
#print axioms MathForgeTsp.projMult_sound
#print axioms MathForgeTsp.liftTriple_admissible
#print axioms MathForgeTsp.graphic_completeness_lift_exact
#print axioms MathForgeTsp.graphic_completeness_factor8
#print axioms MathForgeTsp.graphic_soundness_projection
#print axioms MathForgeTsp.graphic_tsp_ratio_exact
