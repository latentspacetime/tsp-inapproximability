/-
  MathForgeTsp/TransferMatrixBridge.lean
  Real-valued 4x4 Perron-Frobenius sub-eigenvector trace bound, exact transfer matrices
  for Metric TSP [10, 9, 9] and ATSP [5], convexity of `negBinEntropy`, `Phi_block`,
  and `Phi_atsp` over dyadic boxes / intervals, and the split Laurent domination lemmas
  for `0 ≤ x ≤ d`, `0 < d ≤ 1/100`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
import MathForgeTsp.RealLogBridge

namespace MathForgeTsp

open Matrix

-- ============================================================================
-- 1. ELEMENTARY SUB-EIGENVECTOR TRACE LEMMA OVER ℝ (4x4 MATRICES)
-- ============================================================================

private lemma matrix_pow_nonneg {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i j, 0 ≤ T i j) : ∀ K : ℕ, ∀ i j, 0 ≤ (T ^ K) i j := by
  intro K
  induction K with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro r _
    exact mul_nonneg (hT i r) (ih r j)

private lemma mulVec_mono_vec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (u w : Fin n → ℝ) (h : ∀ j, u j ≤ w j) :
    ∀ i, (T.mulVec u) i ≤ (T.mulVec w) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (h j) (hT i j)

private lemma mulVec_mono_mat {n : ℕ} (T T_hi : Matrix (Fin n) (Fin n) ℝ)
    (hT_le : ∀ i j, T i j ≤ T_hi i j) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) :
    ∀ i, (T.mulVec v) i ≤ (T_hi.mulVec v) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hT_le i j) (hv j)

private lemma pow_mulVec_le {n : ℕ} (T T_hi : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (lam : ℝ)
    (hT_nn : ∀ i j, 0 ≤ T i j)
    (hT_le : ∀ i j, T i j ≤ T_hi i j)
    (hv : ∀ i, 0 < v i)
    (hlam : 0 ≤ lam)
    (hPF : ∀ i, (T_hi.mulVec v) i ≤ lam * v i) :
    ∀ K : ℕ, ∀ i, ((T ^ K).mulVec v) i ≤ lam ^ K * v i := by
  intro K
  induction K with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h1 : (T.mulVec ((T ^ k).mulVec v)) i ≤ (T.mulVec (fun j => lam ^ k * v j)) i :=
      mulVec_mono_vec T hT_nn _ _ ih i
    have hscale : (T.mulVec (fun j => lam ^ k * v j)) i = lam ^ k * (T.mulVec v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : (T.mulVec v) i ≤ (T_hi.mulVec v) i :=
      mulVec_mono_mat T T_hi hT_le v (fun j => le_of_lt (hv j)) i
    have h3 : lam ^ k * (T.mulVec v) i ≤ lam ^ k * (lam * v i) :=
      mul_le_mul_of_nonneg_left (le_trans h2 (hPF i)) (pow_nonneg hlam k)
    calc (T.mulVec ((T ^ k).mulVec v)) i
        ≤ lam ^ k * (T.mulVec v) i := by rwa [← hscale]
      _ ≤ lam ^ k * (lam * v i) := h3
      _ = lam ^ (k + 1) * v i := by rw [pow_succ']; ring

/-- Elementary sub-eigenvector trace bound over `ℝ` (`4×4` nonnegative matrices):
    if `0 ≤ T ≤ T_hi` entrywise, `v > 0`, `lam ≥ 0`, and `T_hi * v ≤ lam * v`,
    then `Matrix.trace (T ^ K) ≤ 4 * lam ^ K` for every `K : ℕ`. -/
theorem pf_trace_le_real (T T_hi : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (lam : ℝ)
    (hT_nn : ∀ i j, 0 ≤ T i j)
    (hT_le : ∀ i j, T i j ≤ T_hi i j)
    (hv : ∀ i, 0 < v i)
    (hlam : 0 ≤ lam)
    (hPF : ∀ i, (T_hi.mulVec v) i ≤ lam * v i) :
    ∀ K : ℕ, Matrix.trace (T ^ K) ≤ 4 * lam ^ K := by
  intro K
  have hdiag : ∀ i : Fin 4, (T ^ K) i i ≤ lam ^ K := by
    intro i
    have hrow := pow_mulVec_le T T_hi v lam hT_nn hT_le hv hlam hPF K i
    have hsingle : (T ^ K) i i * v i ≤ ((T ^ K).mulVec v) i := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.single_le_sum (f := fun j => (T ^ K) i j * v j)
      · intro j _
        exact mul_nonneg (matrix_pow_nonneg T hT_nn K i j) (le_of_lt (hv j))
      · exact Finset.mem_univ i
    have hle : (T ^ K) i i * v i ≤ lam ^ K * v i := le_trans hsingle hrow
    exact le_of_mul_le_mul_right hle (hv i)
  calc Matrix.trace (T ^ K)
      = ∑ i : Fin 4, (T ^ K) i i := rfl
    _ ≤ ∑ _i : Fin 4, lam ^ K := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = 4 * lam ^ K := by simp

-- ============================================================================
-- 2. EXACT 4x4 REAL TRANSFER MATRICES FOR METRIC [10, 9, 9] AND ATSP [5]
-- ============================================================================

/-- Checker transfer matrix `T_ch(E, U)` from `paper_tsp.tex` eq. (1) (all-vertex 0-1-0 automaton). -/
def T_ch (E U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, E * U, 0;
     E, U, 0,     0;
     0, U, 0,     0;
     1, 0, 0,     0]

/-- Contact transfer matrix `T_co(E, C)` from `paper_tsp.tex` eq. (1). -/
def T_co (E C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, E * C, 0;
     0, C, 0,     E;
     0, C, 0,     0;
     0, 0, 0,     0]

/-- Stratum-A indicator pattern for the length-10 segment (`10_A`: `{0, 1, 8, 9}`). -/
def seg10A : List Bool :=
  [true, true, false, false, false, false, false, false, true, true]

/-- Stratum-A indicator pattern for each length-9 segment (`9_A`: `{0, 1, 4, 7, 8}`). -/
def seg9A : List Bool :=
  [true, true, false, false, true, false, false, true, true]

/-- Segment transfer matrix `M_seg * T_co` for a stratum pattern `pat`. -/
def T_seg (E C UA UB : ℝ) (pat : List Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  pat.foldr (fun isA acc => T_ch E (if isA then UA else UB) * acc) (T_co E C)

/-- Metric TSP `[10, 9, 9]` super-block transfer matrix `M_0 T_co * M_1 T_co * M_2 T_co`. -/
def T_metric_superblock (E C UA UB : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T_seg E C UA UB seg10A * T_seg E C UA UB seg9A * T_seg E C UA UB seg9A

/-- ATSP `[5]` single-segment transfer matrix `(T_ch(E, U))^5 * T_co(E, C)`. -/
def T_atsp_block (E C U : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (T_ch E U) ^ 5 * T_co E C

theorem T_ch_nonneg (E U : ℝ) (hE : 0 ≤ E) (hU : 0 ≤ U) :
    ∀ i j : Fin 4, 0 ≤ T_ch E U i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [T_ch, Matrix.vecHead, Matrix.vecTail] <;> positivity

theorem T_co_nonneg (E C : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    ∀ i j : Fin 4, 0 ≤ T_co E C i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [T_co, Matrix.vecHead, Matrix.vecTail] <;> positivity

private lemma matrix_mul_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := by
  intro i j
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro r _
  exact mul_nonneg (hA i r) (hB r j)

theorem T_seg_nonneg (E C UA UB : ℝ) (pat : List Bool)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB) :
    ∀ i j : Fin 4, 0 ≤ T_seg E C UA UB pat i j := by
  unfold T_seg
  induction pat with
  | nil => exact T_co_nonneg E C hE hC
  | cons b rest ih =>
    simp only [List.foldr_cons]
    apply matrix_mul_nonneg
    · split_ifs
      · exact T_ch_nonneg E UA hE hUA
      · exact T_ch_nonneg E UB hE hUB
    · exact ih

theorem T_metric_superblock_nonneg (E C UA UB : ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB) :
    ∀ i j : Fin 4, 0 ≤ T_metric_superblock E C UA UB i j := by
  unfold T_metric_superblock
  apply matrix_mul_nonneg
  · apply matrix_mul_nonneg
    · exact T_seg_nonneg E C UA UB seg10A hE hC hUA hUB
    · exact T_seg_nonneg E C UA UB seg9A hE hC hUA hUB
  · exact T_seg_nonneg E C UA UB seg9A hE hC hUA hUB

theorem T_atsp_block_nonneg (E C U : ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hU : 0 ≤ U) :
    ∀ i j : Fin 4, 0 ≤ T_atsp_block E C U i j := by
  unfold T_atsp_block
  apply matrix_mul_nonneg
  · exact matrix_pow_nonneg (T_ch E U) (T_ch_nonneg E U hE hU) 5
  · exact T_co_nonneg E C hE hC

/-- Instantiation of `pf_trace_le_real` on the Metric TSP `[10, 9, 9]` super-block matrix. -/
theorem pf_trace_metric_superblock (E C UA UB : ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hUA : 0 ≤ UA) (hUB : 0 ≤ UB)
    (T_hi : Matrix (Fin 4) (Fin 4) ℝ)
    (hT_le : ∀ i j, T_metric_superblock E C UA UB i j ≤ T_hi i j)
    (v : Fin 4 → ℝ) (lam : ℝ)
    (hv : ∀ i, 0 < v i) (hlam : 0 ≤ lam)
    (hPF : ∀ i, (T_hi.mulVec v) i ≤ lam * v i) :
    ∀ K : ℕ, Matrix.trace ((T_metric_superblock E C UA UB) ^ K) ≤ 4 * lam ^ K :=
  pf_trace_le_real (T_metric_superblock E C UA UB) T_hi v lam
    (T_metric_superblock_nonneg E C UA UB hE hC hUA hUB) hT_le hv hlam hPF

/-- Instantiation of `pf_trace_le_real` on the ATSP `[5]` block matrix. -/
theorem pf_trace_atsp_block (E C U : ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (T_hi : Matrix (Fin 4) (Fin 4) ℝ)
    (hT_le : ∀ i j, T_atsp_block E C U i j ≤ T_hi i j)
    (v : Fin 4 → ℝ) (lam : ℝ)
    (hv : ∀ i, 0 < v i) (hlam : 0 ≤ lam)
    (hPF : ∀ i, (T_hi.mulVec v) i ≤ lam * v i) :
    ∀ K : ℕ, Matrix.trace ((T_atsp_block E C U) ^ K) ≤ 4 * lam ^ K :=
  pf_trace_le_real (T_atsp_block E C U) T_hi v lam
    (T_atsp_block_nonneg E C U hE hC hU) hT_le hv hlam hPF

-- ============================================================================
-- 3. CONVEXITY OF `negBinEntropy`, `Phi_block` (DYADIC BOX), AND `Phi_atsp`
-- ============================================================================

/-- Negative binary entropy `-H(t) = t ln t + (1 - t) ln(1 - t)` is convex on `[0, 1]`. -/
theorem convexOn_negBinEntropy : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) negBinEntropy := by
  have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x * Real.log x) :=
    Real.convexOn_mul_log.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => (1 - x) * Real.log (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
    have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      nlinarith
    dsimp only
    rw [hcomb]
    exact Real.convexOn_mul_log.2 hx' hy' ha hb hab
  simpa [negBinEntropy] using h1.add h2

/-- Metric TSP `[10, 9, 9]` bulk rate function `Phi_block(xA, xB)`. -/
noncomputable def Phi_block (E C UA0 UB0 UA1 UB1 lam0 lam1 : ℝ) (xA xB : ℝ) : ℝ :=
  Real.log lam0 + Real.log lam1 - 3 * Real.log (E ^ 2 * C) +
  14 * (-xA * Real.log (UA0 * UB1) + negBinEntropy xA +
        (-xB * Real.log (UB0 * UA1) + negBinEntropy xB))

/-- ATSP `[5]` bulk rate function `Phi_atsp(x)`. -/
noncomputable def Phi_atsp (E C U lam : ℝ) (x : ℝ) : ℝ :=
  2 * Real.log lam - Real.log (E * C) +
  5 * (-2 * x * Real.log U + negBinEntropy x)

private lemma convex_linear_add_negBinEntropy (c : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => c * x + negBinEntropy x) := by
  have hlin : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => c * x) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    linarith
  exact hlin.add convexOn_negBinEntropy

private lemma convexOn_Icc_le_endpoints {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {a0 a1 x : ℝ} (ha0 : a0 ∈ Set.Icc (0 : ℝ) 1) (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : a0 ≤ x) (hx1 : x ≤ a1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ f x ≤ (1 - s) * f a0 + s * f a1 := by
  by_cases heq : a0 = a1
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    have hxa : x = a0 := by linarith
    subst hxa
    ring_nf
    exact le_rfl
  · have hlt : a0 < a1 := lt_of_le_of_ne (le_trans hx0 hx1) heq
    have hpos : 0 < a1 - a0 := sub_pos.mpr hlt
    set s : ℝ := (x - a0) / (a1 - a0)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx0) (le_of_lt hpos)
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx1 a0)
    have hx_eq : (1 - s) • a0 + s • a1 = x := by
      simp only [smul_eq_mul, s]
      field_simp [ne_of_gt hpos]
      ring
    refine ⟨s, hs0, hs1, ?_⟩
    have hcvx := hf.2 ha0 ha1 (sub_nonneg.mpr hs1) hs0 (by ring)
    rw [hx_eq] at hcvx
    simpa [smul_eq_mul] using hcvx

/-- Box-corner theorem for `Phi_block`: if `Phi_block ≤ -1/100` at all four corners of
    `[a0, a1] × [b0, b1] ⊆ [0, 1]^2`, then `Phi_block xA xB ≤ -1/100` on the entire closed box. -/
theorem phi_block_convex_box (E C UA0 UB0 UA1 UB1 lam0 lam1 : ℝ)
    (a0 a1 b0 b1 : ℝ)
    (ha0 : a0 ∈ Set.Icc (0 : ℝ) 1) (ha1 : a1 ∈ Set.Icc (0 : ℝ) 1)
    (hb0 : b0 ∈ Set.Icc (0 : ℝ) 1) (hb1 : b1 ∈ Set.Icc (0 : ℝ) 1)
    (h00 : Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a0 b0 ≤ -(1 / 100 : ℝ))
    (h01 : Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a0 b1 ≤ -(1 / 100 : ℝ))
    (h10 : Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a1 b0 ≤ -(1 / 100 : ℝ))
    (h11 : Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a1 b1 ≤ -(1 / 100 : ℝ)) :
    ∀ xA xB, a0 ≤ xA → xA ≤ a1 → b0 ≤ xB → xB ≤ b1 →
      Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 xA xB ≤ -(1 / 100 : ℝ) := by
  intro xA xB hxA0 hxA1 hxB0 hxB1
  set gA : ℝ → ℝ := fun x => (-Real.log (UA0 * UB1)) * x + negBinEntropy x
  set gB : ℝ → ℝ := fun x => (-Real.log (UB0 * UA1)) * x + negBinEntropy x
  set K : ℝ := Real.log lam0 + Real.log lam1 - 3 * Real.log (E ^ 2 * C)
  have hPhi : ∀ u v, Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 u v = K + 14 * (gA u + gB v) := by
    intro u v
    unfold Phi_block
    dsimp only [K, gA, gB]
    ring
  obtain ⟨s, hs0, hs1, hgs⟩ := convexOn_Icc_le_endpoints
    (convex_linear_add_negBinEntropy (-Real.log (UA0 * UB1))) ha0 ha1 hxA0 hxA1
  obtain ⟨t, ht0, ht1, hgt⟩ := convexOn_Icc_le_endpoints
    (convex_linear_add_negBinEntropy (-Real.log (UB0 * UA1))) hb0 hb1 hxB0 hxB1
  have hcomb : Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 xA xB ≤
      (1 - s) * (1 - t) * Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a0 b0 +
      (1 - s) * t * Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a0 b1 +
      s * (1 - t) * Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a1 b0 +
      s * t * Phi_block E C UA0 UB0 UA1 UB1 lam0 lam1 a1 b1 := by
    rw [hPhi xA xB, hPhi a0 b0, hPhi a0 b1, hPhi a1 b0, hPhi a1 b1]
    have hsum : gA xA + gB xB ≤ ((1 - s) * gA a0 + s * gA a1) + ((1 - t) * gB b0 + t * gB b1) :=
      add_le_add hgs hgt
    nlinarith
  have hw00 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
  have hw01 : 0 ≤ (1 - s) * t := mul_nonneg (sub_nonneg.mpr hs1) ht0
  have hw10 : 0 ≤ s * (1 - t) := mul_nonneg hs0 (sub_nonneg.mpr ht1)
  have hw11 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have hsumw : (1 - s) * (1 - t) + (1 - s) * t + s * (1 - t) + s * t = 1 := by ring
  nlinarith

/-- Interval-endpoint theorem for `Phi_atsp`: if `Phi_atsp ≤ -1/100` at both endpoints of
    `[x0, x1] ⊆ [0, 1]`, then `Phi_atsp x ≤ -1/100` for all `x ∈ [x0, x1]`. -/
theorem phi_atsp_convex_interval (E C U lam : ℝ)
    (x0 x1 : ℝ) (hx0 : x0 ∈ Set.Icc (0 : ℝ) 1) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Phi_atsp E C U lam x0 ≤ -(1 / 100 : ℝ))
    (h1 : Phi_atsp E C U lam x1 ≤ -(1 / 100 : ℝ)) :
    ∀ x, x0 ≤ x → x ≤ x1 → Phi_atsp E C U lam x ≤ -(1 / 100 : ℝ) := by
  intro x hx_lo hx_hi
  set g : ℝ → ℝ := fun u => (-2 * Real.log U) * u + negBinEntropy u
  set K : ℝ := 2 * Real.log lam - Real.log (E * C)
  have hPhi : ∀ u, Phi_atsp E C U lam u = K + 5 * g u := by
    intro u
    unfold Phi_atsp
    dsimp only [K, g]
    ring
  obtain ⟨s, hs0, hs1, hgs⟩ := convexOn_Icc_le_endpoints
    (convex_linear_add_negBinEntropy (-2 * Real.log U)) hx0 hx1 hx_lo hx_hi
  have hcomb : Phi_atsp E C U lam x ≤
      (1 - s) * Phi_atsp E C U lam x0 + s * Phi_atsp E C U lam x1 := by
    rw [hPhi x, hPhi x0, hPhi x1]
    dsimp only [g]
    nlinarith
  nlinarith

-- ============================================================================
-- 4. SPLIT LAURENT DOMINATION LEMMAS (`0 ≤ x ≤ d`, `0 < d ≤ 1/100`)
-- ============================================================================

private lemma zpow_le_zpow_of_nonneg_exp {a b : ℝ} {n : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hn : 0 ≤ n) : a ^ n ≤ b ^ n := by
  lift n to ℕ using hn
  simpa using pow_le_pow_left₀ ha hab n

/-- Split Laurent domination for `a ≥ 1`:
    `x^a * d^b = (x / d)^(a - 1) * x * d^(t - 1) ≤ x * d^(t - 1)` where `t = (a : ℤ) + b`. -/
theorem laurent_dom_a_ge_1 (a : ℕ) (b : ℤ) (ha : 1 ≤ a)
    (x d : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hd : 0 < d) :
    let t : ℤ := (a : ℤ) + b
    x ^ a * d ^ b = (x / d) ^ (a - 1) * x * d ^ (t - 1) ∧
    x ^ a * d ^ b ≤ x * d ^ (t - 1) := by
  intro t
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hsplit_a : a = (a - 1) + 1 := by omega
  have hpow_d : d ^ (t - 1) = d ^ (a - 1) * d ^ b := by
    have heq : t - 1 = ((a - 1 : ℕ) : ℤ) + b := by
      dsimp only [t]
      omega
    rw [heq, zpow_add₀ hd_ne, zpow_natCast]
  have hid : x ^ a * d ^ b = (x / d) ^ (a - 1) * x * d ^ (t - 1) := by
    rw [hpow_d, div_pow]
    conv_lhs => rw [hsplit_a, pow_succ]
    have hdp_ne : d ^ (a - 1) ≠ 0 := pow_ne_zero (a - 1) hd_ne
    field_simp [hdp_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hratio_le : x / d ≤ 1 := (div_le_one hd).mpr hxd
  have hratio_nn : 0 ≤ x / d := div_nonneg hx (le_of_lt hd)
  have hpow_le : (x / d) ^ (a - 1) ≤ 1 := pow_le_one₀ hratio_nn hratio_le
  have hdt_nn : 0 ≤ d ^ (t - 1) := zpow_nonneg (le_of_lt hd) (t - 1)
  have h1 : (x / d) ^ (a - 1) * x ≤ 1 * x := mul_le_mul_of_nonneg_right hpow_le hx
  calc (x / d) ^ (a - 1) * x * d ^ (t - 1)
      ≤ 1 * x * d ^ (t - 1) := mul_le_mul_of_nonneg_right h1 hdt_nn
    _ = x * d ^ (t - 1) := by ring

/-- Corollary for `a ≥ 1` and `t ≥ 2` on `0 < d ≤ 1/100`: `x^a * d^b ≤ x * (1/100)^(t - 1)`. -/
theorem laurent_dom_a_ge_1_deg2 (a : ℕ) (b : ℤ) (ha : 1 ≤ a)
    (x d : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hd : 0 < d) (hd0 : d ≤ 1 / 100)
    (ht : 2 ≤ (a : ℤ) + b) :
    x ^ a * d ^ b ≤ x * (1 / 100 : ℝ) ^ ((a : ℤ) + b - 1) := by
  have hbase := (laurent_dom_a_ge_1 a b ha x d hx hxd hd).2
  have hpow : d ^ ((a : ℤ) + b - 1) ≤ (1 / 100 : ℝ) ^ ((a : ℤ) + b - 1) :=
    zpow_le_zpow_of_nonneg_exp (le_of_lt hd) hd0 (by omega)
  exact le_trans hbase (mul_le_mul_of_nonneg_left hpow hx)

/-- Corollary for `a ≥ 1` and `t ≥ 3` on `0 < d ≤ 1/100` (row 2):
    `x^a * d^b ≤ x * d * (1/100)^(t - 2)`. -/
theorem laurent_dom_a_ge_1_deg3 (a : ℕ) (b : ℤ) (ha : 1 ≤ a)
    (x d : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hd : 0 < d) (hd0 : d ≤ 1 / 100)
    (ht : 3 ≤ (a : ℤ) + b) :
    x ^ a * d ^ b ≤ x * d * (1 / 100 : ℝ) ^ ((a : ℤ) + b - 2) := by
  have hbase := (laurent_dom_a_ge_1 a b ha x d hx hxd hd).2
  have hsplit : d ^ ((a : ℤ) + b - 1) = d * d ^ ((a : ℤ) + b - 2) := by
    have heq : (a : ℤ) + b - 1 = 1 + ((a : ℤ) + b - 2) := by omega
    rw [heq, zpow_add₀ (ne_of_gt hd), zpow_one]
  have hpow : d ^ ((a : ℤ) + b - 2) ≤ (1 / 100 : ℝ) ^ ((a : ℤ) + b - 2) :=
    zpow_le_zpow_of_nonneg_exp (le_of_lt hd) hd0 (by omega)
  rw [hsplit, ← mul_assoc] at hbase
  exact le_trans hbase (mul_le_mul_of_nonneg_left hpow (mul_nonneg hx (le_of_lt hd)))

/-- Split Laurent domination for `a = 0` (including `x = 0`): `x^0 * d^b = d^t`, with
    explicit `t ≥ 2` and `t ≥ 3` bounds for `0 < d ≤ 1/100`. -/
theorem laurent_dom_a_eq_0 (b : ℤ) (x d : ℝ) (hd : 0 < d) (hd0 : d ≤ 1 / 100) :
    let t : ℤ := (0 : ℤ) + b
    x ^ 0 * d ^ b = d ^ t ∧
    (2 ≤ t → x ^ 0 * d ^ b ≤ d * (1 / 100 : ℝ) ^ (t - 1)) ∧
    (3 ≤ t → x ^ 0 * d ^ b ≤ d ^ 2 * (1 / 100 : ℝ) ^ (t - 2)) := by
  intro t
  have hid : x ^ 0 * d ^ b = d ^ t := by simp [t]
  refine ⟨hid, ?_, ?_⟩
  · intro ht2
    rw [hid]
    have hsplit : d ^ t = d * d ^ (t - 1) := by
      have heq : t = 1 + (t - 1) := by omega
      conv_lhs => rw [heq, zpow_add₀ (ne_of_gt hd), zpow_one]
    rw [hsplit]
    have hpow := zpow_le_zpow_of_nonneg_exp (le_of_lt hd) hd0 (by omega : 0 ≤ t - 1)
    exact mul_le_mul_of_nonneg_left hpow (le_of_lt hd)
  · intro ht3
    rw [hid]
    have hsplit : d ^ t = d ^ 2 * d ^ (t - 2) := by
      have heq : t = (2 : ℤ) + (t - 2) := by omega
      conv_lhs => rw [heq, zpow_add₀ (ne_of_gt hd)]
      norm_cast
    rw [hsplit]
    have hpow := zpow_le_zpow_of_nonneg_exp (le_of_lt hd) hd0 (by omega : 0 ≤ t - 2)
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg d)

/-- Row-1 Laurent domination for all `a ≥ 0` and `t = a + b ≥ 2` on `0 ≤ x ≤ d ≤ 1/100`:
    `x^a * d^b ≤ d^t ≤ d * (1/100)^(t - 1)`. -/
theorem laurent_dom_row1 (a : ℕ) (b : ℤ)
    (x d : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hd : 0 < d) (hd0 : d ≤ 1 / 100)
    (ht : 2 ≤ (a : ℤ) + b) :
    let t : ℤ := (a : ℤ) + b
    x ^ a * d ^ b ≤ d ^ t ∧ d ^ t ≤ d * (1 / 100 : ℝ) ^ (t - 1) := by
  intro t
  have h1 : x ^ a * d ^ b ≤ d ^ t := by
    have hxa : x ^ a ≤ d ^ a := pow_le_pow_left₀ hx hxd a
    have hdb : 0 ≤ d ^ b := zpow_nonneg (le_of_lt hd) b
    have hmul : x ^ a * d ^ b ≤ d ^ a * d ^ b := mul_le_mul_of_nonneg_right hxa hdb
    have heq : d ^ a * d ^ b = d ^ t := by
      dsimp only [t]
      rw [zpow_add₀ (ne_of_gt hd), zpow_natCast]
    rwa [heq] at hmul
  have h2 : d ^ t ≤ d * (1 / 100 : ℝ) ^ (t - 1) := by
    have hsplit : d ^ t = d * d ^ (t - 1) := by
      have heq : t = 1 + (t - 1) := by omega
      conv_lhs => rw [heq, zpow_add₀ (ne_of_gt hd), zpow_one]
    rw [hsplit]
    have hpow := zpow_le_zpow_of_nonneg_exp (le_of_lt hd) hd0 (by omega : 0 ≤ t - 1)
    exact mul_le_mul_of_nonneg_left hpow (le_of_lt hd)
  exact ⟨h1, h2⟩

end MathForgeTsp
