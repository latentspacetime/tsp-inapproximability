/-
  TspPhase3/Stage4B_Combinatorics.lean
  Stage 4B: Kernel-Checked Abstract Arithmetic, Natural-Number Trace Bound, and Finite Counting Lemmas
  (ZERO `sorry`, ZERO `native_decide`, ONLY standard Lean foundation axioms).

  Formalizes the abstract algebraic/metric inequalities used in paper_tsp.tex:
    - Abstract minimal-cut / lexicographic pruning inequalities (Lemma 2.1 + Lever 1A all-vertex 0-1-0)
    - Deterministic corner-exclusion inequalities (Lemma 2.2 for [10, 9, 9] and Theorem 4.1 for ATSP [5])
    - Iterated 4x4 Perron-Frobenius trace bound Tr(T^K) <= 4 * lam^K over Nat
    - Finite double-counting pigeonhole existence + explicit K1 union-bound arithmetic (zero measure theory)
    - Finite certificate-bundle theorems (cert_bundle_105_104, cert_bundle_graphic_241_240, cert_bundle_atsp_66_65)
  Real-analysis semantic bridges (linking rational/Nat lemmas to real ln and rational matrices)
  and concrete graph-level reduction steps (Metric/Graphic TSP wiring, KLS ATSP wiring, poly-time
  computability, and Chlebik-Chlebikova Theorem 2 composition) are paper-level proofs.
-/
import TspPhase3.Stage4A_Certs

namespace TspPhase3

-- ============================================================================
-- PAPER LEMMA 2.1: ABSTRACT MINIMAL-CUT PRUNING + LEVER 1A ALL-VERTEX 0-1-0
-- ============================================================================

/-- Abstract cut state recording (cycleCut, matchCut, contactCount, setSize). -/
structure CutMetrics where
  cycleCut : Int
  matchCut : Int
  contacts : Int
  size : Int

/-- Deficit for Metric TSP amplifier (w_cycle = 1, w_match = 2, w_contact = 2). -/
def deficitMetric (m : CutMetrics) : Int :=
  m.cycleCut + 2 * m.matchCut - 2 * m.contacts

/-- Strict lexicographic minimality ordering on (Delta, |S cap C|, |S|). -/
def lexBetter (a b : CutMetrics) : Prop :=
  deficitMetric a < deficitMetric b ∨
  (deficitMetric a = deficitMetric b ∧ a.contacts < b.contacts) ∨
  (deficitMetric a = deficitMetric b ∧ a.contacts = b.contacts ∧ a.size < b.size)

/-- Paper Lemma 2.1(1) arithmetic step: deleting a mismatched selected checker strictly improves (Delta, |S cap C|, |S|). -/
theorem lemma21_no_mismatched_checker
    (m : CutMetrics) (dCycle : Int) (hdCycle : dCycle ≤ 2) :
    let m' : CutMetrics := ⟨m.cycleCut + dCycle, m.matchCut - 1, m.contacts, m.size - 1⟩
    lexBetter m' m := by
  dsimp only [lexBetter, deficitMetric]
  by_cases h : dCycle < 2
  · left; omega
  · right; right; omega

/-- Paper Lemma 2.1(2a) arithmetic step: deleting a 0-1-0 contact preserves Delta and strictly shrinks |S cap C|. -/
theorem lemma21_no_010_contact (m : CutMetrics) :
    let m' : CutMetrics := ⟨m.cycleCut - 2, m.matchCut, m.contacts - 1, m.size - 1⟩
    lexBetter m' m := by
  dsimp only [lexBetter, deficitMetric]
  right; left; omega

/-- Paper Lemma 2.1(2b) arithmetic step: adding a 1-0-1 contact when |S cap C| < k strictly decreases Delta by 4. -/
theorem lemma21_no_101_contact_interior (m : CutMetrics) :
    let m' : CutMetrics := ⟨m.cycleCut - 2, m.matchCut, m.contacts + 1, m.size + 1⟩
    deficitMetric m' = deficitMetric m - 4 ∧ lexBetter m' m := by
  dsimp only [lexBetter, deficitMetric]
  constructor
  · omega
  · left; omega

/-- Paper Lemma 2.1(2c) arithmetic step: at |S cap C| = k, passing to complement and deleting the now 0-1-0 contact
    preserves Delta and strictly decreases |S cap C| from k to k - 1. -/
theorem lemma21_no_101_contact_half (m : CutMetrics) (k : Int) (hk : m.contacts = k) :
    let mCompDel : CutMetrics := ⟨m.cycleCut - 2, m.matchCut, (2 * k - m.contacts) - 1, m.size⟩
    deficitMetric mCompDel = deficitMetric m ∧ mCompDel.contacts = k - 1 := by
  dsimp only [deficitMetric]
  omega

/-- Paper Lemma 2.1(3) (Lever 1A) arithmetic step: deleting a 0-1-0 checker u together with
    its matched checker pi(u) leaves matchCut = 0 and contacts unchanged, decreases cycleCut on V0 by 2,
    increases cycleCut on V1 by at most 2, and strictly shrinks |S| by 2. -/
theorem lemma21_lever1A_no_010_checker
    (m : CutMetrics) (dCycle1 : Int) (hd1 : dCycle1 ≤ 2) :
    let m' : CutMetrics := ⟨m.cycleCut - 2 + dCycle1, m.matchCut, m.contacts, m.size - 2⟩
    lexBetter m' m := by
  dsimp only [lexBetter, deficitMetric]
  by_cases h : dCycle1 < 2
  · left; omega
  · right; right; omega

-- ============================================================================
-- PAPER LEMMA 2.2 / THEOREM 4.1: DETERMINISTIC CORNER EXCLUSIONS ([10,9,9] & ATSP [5])
-- ============================================================================

/-- Paper Lemma 2.2(a) arithmetic step for [10, 9, 9]: 27*eps1Num*K <= 4*eps1Den*(aA+aB) scales by 14 to 56*(aA+aB) >= 27*eps1*(14K). -/
theorem lemma22_lower_105 (eps1Num eps1Den K aA aB : Nat)
    (_hK : 0 < K) (_hDen : 0 < eps1Den)
    (hIneq : 27 * eps1Num * K ≤ 4 * eps1Den * (aA + aB)) :
    27 * eps1Num * (14 * K) ≤ 56 * eps1Den * (aA + aB) := by
  have h1 : 27 * eps1Num * (14 * K) = 14 * (27 * eps1Num * K) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (27 * eps1Num) 14, Nat.mul_assoc]
  have h2 : 56 * eps1Den * (aA + aB) = 14 * (4 * eps1Den * (aA + aB)) := by
    have h56 : 56 = 14 * 4 := by decide
    rw [h56, Nat.mul_assoc 14 4 eps1Den, Nat.mul_assoc 14 (4 * eps1Den) (aA + aB)]
  rw [h1, h2]
  exact Nat.mul_le_mul_left 14 hIneq

/-- Paper Lemma 2.2(b) arithmetic step for [10, 9, 9]: 3*K <= (14*K - aA) + (14*K - aB) implies aA + aB <= 25*K. -/
theorem lemma22_upper_105 (K aA aB : Nat)
    (haA : aA ≤ 14 * K) (haB : aB ≤ 14 * K)
    (hComp : 3 * K ≤ (14 * K - aA) + (14 * K - aB)) :
    aA + aB ≤ 25 * K := by
  omega

/-- Paper Theorem 4.1 arithmetic step for ATSP [5] (tau = 5): upper corner bound 10*K - 2*a >= K implies 2*a <= 9*K (x <= 9/10). -/
theorem thm41_upper_atsp66 (K a : Nat) (ha : a ≤ 5 * K) (hComp : K ≤ 2 * (5 * K - a)) :
    2 * a ≤ 9 * K := by
  omega

-- ============================================================================
-- ITERATED PERRON-FROBENIUS TRACE BOUND (4x4 NONNEGATIVE MATRICES OVER NAT)
-- ============================================================================

/-- 4-vector and 4x4 matrix over Nat (exact scaled nonnegative arithmetic). -/
abbrev Vec4 := Fin 4 → Nat
abbrev Mat4 := Fin 4 → Fin 4 → Nat

def matVec4 (M : Mat4) (v : Vec4) : Vec4 :=
  fun i => M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3

def matMul4 (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def matId4 : Mat4 := fun i j => if i = j then 1 else 0

def matPow4 (M : Mat4) : Nat → Mat4
  | 0 => matId4
  | k + 1 => matMul4 M (matPow4 M k)

def trace4 (M : Mat4) : Nat := M 0 0 + M 1 1 + M 2 2 + M 3 3

theorem matVec4_mono (M : Mat4) (u v : Vec4) (h : ∀ i, u i ≤ v i) :
    ∀ i, matVec4 M u i ≤ matVec4 M v i := by
  intro i
  unfold matVec4
  have h0 := Nat.mul_le_mul_left (M i 0) (h 0)
  have h1 := Nat.mul_le_mul_left (M i 1) (h 1)
  have h2 := Nat.mul_le_mul_left (M i 2) (h 2)
  have h3 := Nat.mul_le_mul_left (M i 3) (h 3)
  omega

theorem matVec4_scale (M : Mat4) (c : Nat) (v : Vec4) :
    ∀ i, matVec4 M (fun j => c * v j) i = c * matVec4 M v i := by
  intro i
  unfold matVec4
  have r : ∀ a b : Nat, a * (c * b) = c * (a * b) := fun a b => by
    rw [← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]
  rw [r, r, r, r]
  simp only [Nat.mul_add]

theorem matMul4_vec (A B : Mat4) (v : Vec4) :
    ∀ i, matVec4 (matMul4 A B) v i = matVec4 A (matVec4 B v) i := by
  intro i
  unfold matVec4 matMul4
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem matPow4_vec_le (T : Mat4) (v : Vec4) (lam : Nat)
    (hPF : ∀ i, matVec4 T v i ≤ lam * v i) :
    ∀ K i, matVec4 (matPow4 T K) v i ≤ lam ^ K * v i := by
  intro K
  induction K with
  | zero =>
    intro i
    match i with
    | ⟨0, _⟩ => simp [matPow4, matVec4, matId4]
    | ⟨1, _⟩ => simp [matPow4, matVec4, matId4]
    | ⟨2, _⟩ => simp [matPow4, matVec4, matId4]
    | ⟨3, _⟩ => simp [matPow4, matVec4, matId4]
  | succ k ih =>
    intro i
    rw [matPow4, matMul4_vec]
    have h1 := matVec4_mono T _ _ ih i
    rw [matVec4_scale] at h1
    have h2 := Nat.mul_le_mul_left (lam ^ k) (hPF i)
    have h3 : lam ^ k * (lam * v i) = lam ^ (k + 1) * v i := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    omega

/-- Elementary cancellation for Nat multiplication on the right. -/
theorem nat_le_of_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := Nat.lt_of_not_ge hle
    have hmul : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
    omega

/-- Iterated Perron-Frobenius Trace Bound (over Nat): For any nonnegative 4x4 matrix T and strictly positive vector v,
    T * v <= lam * v implies Tr(T^K) <= 4 * lam^K for every K >= 0. -/
theorem pf_trace_le (T : Mat4) (v : Vec4) (lam : Nat)
    (hv : ∀ i, 0 < v i) (hPF : ∀ i, matVec4 T v i ≤ lam * v i) (K : Nat) :
    trace4 (matPow4 T K) ≤ 4 * lam ^ K := by
  have diagLe : ∀ i : Fin 4, matPow4 T K i i ≤ lam ^ K := by
    intro i
    have hrow := matPow4_vec_le T v lam hPF K i
    have hdiag : matPow4 T K i i * v i ≤ matVec4 (matPow4 T K) v i := by
      unfold matVec4
      match i with
      | ⟨0, h⟩ => have heq : (⟨0, h⟩ : Fin 4) = 0 := rfl; rw [heq]; omega
      | ⟨1, h⟩ => have heq : (⟨1, h⟩ : Fin 4) = 1 := rfl; rw [heq]; omega
      | ⟨2, h⟩ => have heq : (⟨2, h⟩ : Fin 4) = 2 := rfl; rw [heq]; omega
      | ⟨3, h⟩ => have heq : (⟨3, h⟩ : Fin 4) = 3 := rfl; rw [heq]; omega
    have hle : matPow4 T K i i * v i ≤ lam ^ K * v i := Nat.le_trans hdiag hrow
    exact nat_le_of_mul_right (hv i) hle
  have d0 := diagLe 0
  have d1 := diagLe 1
  have d2 := diagLe 2
  have d3 := diagLe 3
  unfold trace4
  omega

-- ============================================================================
-- FINITE DOUBLE-COUNTING EXISTENCE THEOREM (ZERO MEASURE THEORY)
-- ============================================================================

/-- Sum of a Nat-valued function over a list. -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

/-- Finite double-counting pigeonhole: if sum_{x in L} bad(x) < L.length,
    then there exists an explicit element x in L with bad(x) = 0! -/
theorem finite_double_counting_exists {α : Type} (L : List α) (bad : α → Nat)
    (hLt : listSum bad L < L.length) :
    ∃ x ∈ L, bad x = 0 := by
  induction L with
  | nil => simp [listSum] at hLt
  | cons a t ih =>
    by_cases ha : bad a = 0
    · exact ⟨a, List.Mem.head t, ha⟩
    · have ha1 : 1 ≤ bad a := Nat.pos_of_ne_zero ha
      have hSub : listSum bad t < t.length := by
        simp [listSum] at hLt
        omega
      obtain ⟨x, hxMem, hxBad⟩ := ih hSub
      exact ⟨x, List.Mem.tail a hxMem, hxBad⟩

/-- Explicit K1 threshold arithmetic: for any integer K >= 1 and rational c = cNum/cDen > 0,
    if K * cNum^5 > 16 * 15^4 * 120 * cDen^5 (equivalently K > K1 := 16 * 15^4 * 120 / c^5),
    then 16 * (14*K + 1)^4 * 120 * cDen^5 < (cNum * K)^5 (combining with the elementary
    paper-level inequality e^u >= u^5 / 120 to bound the union sum below 1). -/
theorem explicit_K1_union_bound (K cNum cDen : Nat)
    (hK : 1 ≤ K) (_hc : 0 < cNum) (_hcd : 0 < cDen)
    (hThresh : 16 * (15 ^ 4) * 120 * (cDen ^ 5) < (cNum ^ 5) * K) :
    16 * ((14 * K + 1) ^ 4) * 120 * (cDen ^ 5) < (cNum * K) ^ 5 := by
  have h14 : 14 * K + 1 ≤ 15 * K := by omega
  have hPow4 : (14 * K + 1) ^ 4 ≤ (15 * K) ^ 4 := Nat.pow_le_pow_left h14 4
  have hPow4Eq : (15 * K) ^ 4 = (15 ^ 4) * (K ^ 4) := Nat.mul_pow 15 K 4
  have hPow5Eq : (cNum * K) ^ 5 = (cNum ^ 5) * (K ^ 5) := Nat.mul_pow cNum K 5
  have hK4pos : 0 < K ^ 4 := Nat.pow_pos hK
  have hMul := Nat.mul_lt_mul_of_pos_right hThresh hK4pos
  have hLHS : 16 * ((14 * K + 1) ^ 4) * 120 * (cDen ^ 5)
      ≤ 16 * (15 ^ 4) * 120 * (cDen ^ 5) * (K ^ 4) := by
    have hstep1 : 16 * ((14 * K + 1) ^ 4) ≤ 16 * ((15 ^ 4) * (K ^ 4)) := by
      rw [← hPow4Eq]; exact Nat.mul_le_mul_left 16 hPow4
    have hstep2 := Nat.mul_le_mul_right (120 * (cDen ^ 5)) hstep1
    have hEqL : 16 * ((14 * K + 1) ^ 4) * (120 * (cDen ^ 5)) = 16 * ((14 * K + 1) ^ 4) * 120 * (cDen ^ 5) := by
      simp only [Nat.mul_assoc]
    have hEqR : 16 * ((15 ^ 4) * (K ^ 4)) * (120 * (cDen ^ 5)) = 16 * (15 ^ 4) * 120 * (cDen ^ 5) * (K ^ 4) := by
      have : ∀ a b c d e : Nat, a * (b * c) * (d * e) = a * b * d * e * c := fun a b c d e => by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm c (d * e), Nat.mul_assoc]
      exact this 16 (15 ^ 4) (K ^ 4) 120 (cDen ^ 5)
    rw [← hEqL, ← hEqR]
    exact hstep2
  have hRHS : (cNum ^ 5) * K * (K ^ 4) = (cNum * K) ^ 5 := by
    rw [hPow5Eq, Nat.mul_assoc]
    have : K * (K ^ 4) = K ^ 5 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [this]
  rw [← hRHS]
  exact Nat.lt_of_le_of_lt hLHS hMul

-- ============================================================================
-- CERTIFICATE-BUNDLE THEOREMS (METRIC 105/104, GRAPHIC 241/240, ATSP 66/65)
-- ============================================================================

/-- Certificate-Bundle Theorem 1 (Metric TSP 105/104 Finite Checks & Exact Ratio):
    Conjunction of ALL Stage 4A kernel-checked Boolean predicates for tau = 28/3 ([10, 9, 9])
    plus exact base completeness/soundness ratio arithmetic (104 vs 105).
    Real-analysis semantics, concrete graph reductions, poly-time computability, and
    composition with Chlebik-Chlebikova (2022) Theorem 2 are paper-level proofs. -/
theorem cert_bundle_105_104 :
    checkQuadtree105 = true ∧
    checkAllBoxes105 = true ∧
    verifySmallStrip105 = true ∧
    verifyNagdaGadget936 = true ∧
    (3 * 28 + 2 * 10 = 104) ∧
    (3 * 28 + 2 * 10 + 1 = 105) ∧
    (105 * 106 > 104 * 107) ∧
    (105 * 110 > 104 * 111) := by
  exact ⟨thm_quadtree_105, thm_bulk_105, thm_strip_105, thm_gadget_936,
         by decide, by decide, by decide, by decide⟩

/-- Certificate-Bundle Theorem 2 (Graphic TSP 241/240 Finite Checks & Exact Ratio):
    Conjunction of Stage 4A Metric checks, the 3-edge-path pattern audit (5 admissible patterns),
    and exact ratio arithmetic (240 vs 241 > 2639/2634 > 535/534). -/
theorem cert_bundle_graphic_241_240 :
    checkQuadtree105 = true ∧
    checkAllBoxes105 = true ∧
    verifySmallStrip105 = true ∧
    verifyNagdaGadget936 = true ∧
    verifyGraphic3Path = true ∧
    (7 * 28 + 2 * 10 + 4 * 6 = 240) ∧
    (7 * 28 + 2 * 10 + 4 * 6 + 1 = 241) ∧
    (241 * 2634 > 240 * 2639) ∧
    (241 * 534 > 240 * 535) := by
  exact ⟨thm_quadtree_105, thm_bulk_105, thm_strip_105, thm_gadget_936, thm_graphic_3path,
         by decide, by decide, by decide, by decide⟩

/-- Certificate-Bundle Theorem 3 (ATSP 66/65 Finite Checks & Exact Ratio):
    Conjunction of Stage 4A 10-interval cover, y=sqrt(x) Laurent polynomial check (> 57/100 margins),
    34-config KLS checker audit, 32-config-per-contact KLS dishonest audit, 8-case honest G_j^{3A}
    audit, and exact ratio arithmetic (65 vs 66 > 75/74). -/
theorem cert_bundle_atsp_66_65 :
    checkAtspAll66 = true ∧
    (9 * 5 + 20 = 65) ∧
    (9 * 5 + 21 = 66) ∧
    (66 * 74 > 65 * 75) := by
  exact ⟨thm_atsp_66_65, by decide, by decide, by decide⟩

end TspPhase3
