/-
  MathForgeTsp/RealLogBridge.lean
  Real-analysis soundness bridge for the exact integer/rational interval arithmetic
  kernel (`TspPhase3.RatKernel`) against Mathlib's `Real.log` and `Real.exp`,
  plus elementary exponential Taylor lower bounds and the binomial entropy lower bound.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace MathForgeTsp

-- ============================================================================
-- 1. MIRRORED EXACT RATIONAL & FIXED-POINT KERNEL DEFINITIONS (RatKernel.lean)
-- ============================================================================

/-- Exact rational number num / den with den > 0. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩
def pos (n : Int) (denPred : Nat) : Q := ⟨n, denPred + 1, Nat.succ_pos denPred⟩

def add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def leBool (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def ltBool (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def eqBool (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def mid (a b : Q) : Q :=
  if _h : a.den = b.den then
    ⟨a.num + b.num, a.den * 2, Nat.mul_pos a.den_pos (by decide)⟩
  else
    ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den * 2,
     Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) (by decide)⟩

def isPos (a : Q) : Bool := decide (0 < a.num)

end Q

/-- Fixed-point scale S = 10^9. -/
def SCALE : Nat := 1000000000
def SCALE_I : Int := 1000000000

/-- Exact floor((a * b) / c) for Nat with c > 0. -/
def mulDivFloor (a b c : Nat) : Nat := (a * b) / c

/-- Exact ceil((a * b) / c) for Nat with c > 0. -/
def mulDivCeil (a b c : Nat) : Nat := (a * b + c - 1) / c

/-- Kernel proof that mulDivCeil is a sound upper bound: a * b <= mulDivCeil a b c * c. -/
theorem mulDivCeil_sound (a b c : Nat) (hc : 0 < c) :
    a * b ≤ mulDivCeil a b c * c := by
  unfold mulDivCeil
  have h1 : a * b + c - 1 = (a * b + c - 1) / c * c + (a * b + c - 1) % c := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (a * b + c - 1) c).symm
  have h2 : (a * b + c - 1) % c < c := Nat.mod_lt _ hc
  omega

/-- Kernel proof that mulDivFloor is a sound lower bound: mulDivFloor a b c * c <= a * b. -/
theorem mulDivFloor_sound (a b c : Nat) :
    mulDivFloor a b c * c ≤ a * b := by
  unfold mulDivFloor
  simpa [Nat.mul_comm] using Nat.mul_div_le (a * b) c

/-- Directed-rounding fixed-point interval [lo/SCALE, hi/SCALE]. -/
structure FixI where
  lo : Int
  hi : Int
deriving Repr

def FixI.add (a b : FixI) : FixI := ⟨a.lo + b.lo, a.hi + b.hi⟩

def FixI.scaleInt (a : FixI) (k : Int) : FixI :=
  if k ≥ 0 then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

/-- Exact Taylor enclosure of ln(num/den) for num/den in [1/2, 2] using 10 odd terms (k = 0..9). -/
def lnReducedAux (k : Nat) (pLo pHi t2Lo t2Hi sLo sHi : Nat) : Nat × Nat × Nat :=
  match k with
  | 0 => (sLo, sHi, pHi)
  | k' + 1 =>
    let idx := 9 - k'
    let denom := 2 * idx + 1
    let sLo' := sLo + pLo / denom
    let sHi' := sHi + (pHi + denom - 1) / denom
    let pLo' := mulDivFloor pLo t2Lo SCALE
    let pHi' := mulDivCeil pHi t2Hi SCALE
    lnReducedAux k' pLo' pHi' t2Lo t2Hi sLo' sHi'

def lnReduced (num den : Nat) : FixI :=
  if num == 0 || den == 0 || num * 2 < den || num > den * 2 then
    ⟨Int.neg (SCALE_I * 1000), SCALE_I * 1000⟩
  else
    let signNeg := decide (num < den)
    let tNum := if signNeg then den - num else num - den
    let tDen := num + den
    let tLo := mulDivFloor tNum SCALE tDen
    let tHi := mulDivCeil tNum SCALE tDen
    let t2Lo := mulDivFloor tLo tLo SCALE
    let t2Hi := mulDivCeil tHi tHi SCALE
    let (sLo, sHi, pHi) := lnReducedAux 10 tLo tHi t2Lo t2Hi 0 0
    let err := pHi / 8 + 2
    let magLo := Int.ofNat (2 * sLo)
    let magHi := Int.ofNat (2 * sHi + err)
    if signNeg then ⟨-magHi, -magLo⟩ else ⟨magLo, magHi⟩

/-- Literal precomputed enclosure of ln(2) in SCALE=10^9 units, certified ONCE in kernel. -/
def LN2_I : FixI := ⟨693147150, 693147220⟩

theorem ln2_enclosure_sound :
    LN2_I.lo ≤ (lnReduced 2 1).lo ∧ (lnReduced 2 1).hi ≤ LN2_I.hi := by decide

/-- Multi-stride power-of-2 reduction to [1/2, 2]. -/
def reduceStride (stride pow2 : Nat) : Nat → Nat → Nat → Int → Nat × Nat × Int
  | 0, n, d, m => (n, d, m)
  | f + 1, n, d, m =>
    if n > d * pow2 then reduceStride stride pow2 f n (d * pow2) (m + Int.ofNat stride)
    else if n * pow2 < d then reduceStride stride pow2 f (n * pow2) d (m - Int.ofNat stride)
    else (n, d, m)

def reduceToUnit (num den : Nat) : Nat × Nat × Int :=
  let (n1, d1, m1) := reduceStride 32 4294967296 8 num den 0
  let (n2, d2, m2) := reduceStride 8 256 6 n1 d1 m1
  let (n3, d3, m3) := reduceStride 2 4 6 n2 d2 m2
  reduceStride 1 2 4 n3 d3 m3

def lnRatio (num den : Nat) : FixI :=
  let (n', d', m) := reduceToUnit num den
  (lnReduced n' d').add (LN2_I.scaleInt m)

def lnQ (q : Q) : FixI :=
  lnRatio q.num.natAbs q.den

/-- Upper bound on -H(x) = x ln x + (1-x) ln(1-x) in SCALE units for x in [0, 1]. -/
def negHUpper (x : Q) : Int :=
  if x.num == 0 || x.eqBool (Q.ofNat 1) then 0
  else
    let lxHi := (lnQ x).hi
    let oneM := (Q.ofNat 1).sub x
    let l1Hi := (lnQ oneM).hi
    if lxHi > 0 || l1Hi > 0 then SCALE_I
    else
      let t1 := Int.ofNat (mulDivFloor x.num.natAbs lxHi.natAbs x.den)
      let t2 := Int.ofNat (mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den)
      Int.neg (t1 + t2)

/-- Upper bound on -x * val in SCALE units for x >= 0. -/
def mulNegXUpper (x : Q) (val : Int) : Int :=
  if x.num == 0 || val == 0 then 0
  else if val > 0 then
    Int.neg (Int.ofNat (mulDivFloor x.num.natAbs val.natAbs x.den))
  else
    Int.ofNat (mulDivCeil x.num.natAbs val.natAbs x.den)

/-- Negative binary entropy `-H(t) = t * ln t + (1 - t) * ln(1 - t)` (with `0 * ln 0 = 0`). -/
noncomputable def negBinEntropy (t : ℝ) : ℝ :=
  t * Real.log t + (1 - t) * Real.log (1 - t)

-- ============================================================================
-- 2. ANALYTIC TAYLOR ENCLOSURE FOR ln((1 + t) / (1 - t)) ON [0, 1/3]
-- ============================================================================

private noncomputable def oddLogSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, t ^ (2 * i + 1) / (2 * i + 1 : ℝ)

private lemma hasDerivAt_oddLogSum (n : ℕ) (t : ℝ) :
    HasDerivAt (oddLogSum n) (∑ i ∈ Finset.range n, t ^ (2 * i)) t := by
  unfold oddLogSum
  have hterm : ∀ i ∈ Finset.range n,
      HasDerivAt (fun x : ℝ => x ^ (2 * i + 1) / (2 * i + 1 : ℝ)) (t ^ (2 * i)) t := by
    intro i _
    have hp := (hasDerivAt_pow (2 * i + 1) t).div_const (2 * i + 1 : ℝ)
    have hne : (2 * i + 1 : ℝ) ≠ 0 := by positivity
    convert hp using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hne]
  simpa using HasDerivAt.sum hterm

private lemma geom_sum_sq (n : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    ∑ i ∈ Finset.range n, t ^ (2 * i) = (1 - t ^ (2 * n)) / (1 - t ^ 2) := by
  have hrew : ∀ i : ℕ, t ^ (2 * i) = (t ^ 2) ^ i := fun i => by rw [← pow_mul]
  simp_rw [hrew]
  rw [geom_sum_eq]
  · rw [← pow_mul]
    have h1 : (t ^ 2) ^ n - 1 = -(1 - t ^ (2 * n)) := by rw [← pow_mul]; ring
    have h2 : t ^ 2 - 1 = -(1 - t ^ 2) := by ring
    rw [← pow_mul] at h1
    rw [h1, h2, neg_div_neg_eq]
  · intro h
    apply ht
    linarith

private lemma hasDerivAt_log_ratio (t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have h1ne : 1 + t ≠ 0 := ne_of_gt h1
  have h2ne : 1 - t ≠ 0 := ne_of_gt h2
  have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := hd1.div hd2 h2ne
  have hpos : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1ne h2ne
  have hlog := hdiv.log hpos
  convert hlog using 1
  have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [hsq]
  field_simp [h1ne, h2ne]
  ring

private lemma log_ratio_bounds (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * oddLogSum 10 t ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * oddLogSum 10 t + t ^ 21 / 8 := by
  set f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * oddLogSum 10 x
  set g : ℝ → ℝ := fun x => x ^ 21 / 8 - f x
  have hderiv_f : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 * x ^ 20 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hf1 := hasDerivAt_log_ratio x hx1 hx2
    have hf2 := (hasDerivAt_oddLogSum 10 x).const_mul 2
    convert hf1.sub hf2 using 1
    rw [geom_sum_sq 10 x hsq]
    field_simp [hsq]
    ring
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro x hx
      exact (hderiv_f x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv_f x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      rw [(hderiv_f x hxm).deriv]
      have h1 : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
      have h2 : 0 ≤ x ^ 20 := by positivity
      exact div_nonneg (by positivity) (le_of_lt h1)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt g ((21 / 8 : ℝ) * x ^ 20 - 2 * x ^ 20 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y ^ 21 / 8) ((21 / 8 : ℝ) * x ^ 20) x := by
      have hp := (hasDerivAt_pow 21 x).div_const (8 : ℝ)
      convert hp using 1
      norm_num
      ring
    exact h1.sub (hderiv_f x hx)
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro x hx
      exact (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
      rw [(hg_deriv x hxm).deriv]
      have hden : 8 / 9 ≤ 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
      have hden_pos : 0 < 1 - x ^ 2 := by linarith
      have hx20 : 0 ≤ x ^ 20 := by positivity
      have hle : 2 * x ^ 20 / (1 - x ^ 2) ≤ (9 / 4 : ℝ) * x ^ 20 := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨le_rfl, by norm_num⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨ht0, ht1⟩
  have hf0 : f 0 = 0 := by
    simp [f, oddLogSum]
  have hg0 : g 0 = 0 := by
    simp [g, hf0]
  have hfl := hf_mono h0_mem ht_mem ht0
  have hgl := hg_mono h0_mem ht_mem ht0
  rw [hf0] at hfl
  rw [hg0] at hgl
  dsimp only [f, g] at hfl hgl
  constructor
  · linarith
  · linarith

-- ============================================================================
-- 3. DISCRETE LOOP INVARIANT FOR `lnReducedAux` AND `lnReduced_sound`
-- ============================================================================

private lemma mulDivFloor_real_le (a b c : Nat) (hc : 0 < c) :
    (mulDivFloor a b c : ℝ) ≤ (a : ℝ) * (b : ℝ) / (c : ℝ) := by
  have hc' : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [le_div_iff₀ hc']
  have h := mulDivFloor_sound a b c
  exact_mod_cast h

private lemma mulDivCeil_real_ge (a b c : Nat) (hc : 0 < c) :
    (a : ℝ) * (b : ℝ) / (c : ℝ) ≤ (mulDivCeil a b c : ℝ) := by
  have hc' : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [div_le_iff₀ hc']
  have h := mulDivCeil_sound a b c hc
  exact_mod_cast h

private lemma lnReducedAux_sound (k : Nat) (hk : k ≤ 10)
    (t : ℝ) (ht : 0 ≤ t)
    (pLo pHi t2Lo t2Hi sLo sHi : Nat)
    (ht2Lo : (t2Lo : ℝ) / SCALE ≤ t ^ 2)
    (ht2Hi : t ^ 2 ≤ (t2Hi : ℝ) / SCALE)
    (hpLo : (pLo : ℝ) / SCALE ≤ t ^ (2 * (10 - k) + 1))
    (hpHi : t ^ (2 * (10 - k) + 1) ≤ (pHi : ℝ) / SCALE)
    (hsLo : (sLo : ℝ) / SCALE ≤ oddLogSum (10 - k) t)
    (hsHi : oddLogSum (10 - k) t ≤ (sHi : ℝ) / SCALE) :
    let res := lnReducedAux k pLo pHi t2Lo t2Hi sLo sHi
    (res.1 : ℝ) / SCALE ≤ oddLogSum 10 t ∧
    oddLogSum 10 t ≤ (res.2.1 : ℝ) / SCALE ∧
    t ^ 21 ≤ (res.2.2 : ℝ) / SCALE := by
  induction k generalizing pLo pHi sLo sHi with
  | zero =>
    simp only [lnReducedAux, Nat.sub_zero]
    exact ⟨hsLo, hsHi, hpHi⟩
  | succ k' ih =>
    have hk' : k' ≤ 10 := Nat.le_of_succ_le hk
    have hidx : 9 - k' = 10 - (k' + 1) := by omega
    have hnext : 10 - k' = (10 - (k' + 1)) + 1 := by omega
    have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
    have hSposN : 0 < SCALE := by norm_num [SCALE]
    set idx := 9 - k'
    set denom := 2 * idx + 1
    have hdenom_pos : 0 < denom := by omega
    have hdenom_posR : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hdenom_pos
    have hsum_step : oddLogSum (10 - k') t = oddLogSum (10 - (k' + 1)) t + t ^ (2 * idx + 1) / (denom : ℝ) := by
      rw [hnext, oddLogSum, Finset.sum_range_succ, ← oddLogSum, hidx]
      simp [denom]
    -- sLo' bound
    have hsLo' : ((sLo + pLo / denom : Nat) : ℝ) / SCALE ≤ oddLogSum (10 - k') t := by
      rw [hsum_step, Nat.cast_add, add_div]
      have hdiv : ((pLo / denom : Nat) : ℝ) ≤ (pLo : ℝ) / (denom : ℝ) := by
        rw [le_div_iff₀ hdenom_posR]
        have h := Nat.div_mul_le_self pLo denom
        exact_mod_cast h
      have hterm : ((pLo / denom : Nat) : ℝ) / SCALE ≤ t ^ (2 * idx + 1) / (denom : ℝ) := by
        calc ((pLo / denom : Nat) : ℝ) / SCALE
            ≤ ((pLo : ℝ) / (denom : ℝ)) / SCALE := div_le_div_of_nonneg_right hdiv (le_of_lt hSpos)
          _ = ((pLo : ℝ) / SCALE) / (denom : ℝ) := by ring
          _ ≤ t ^ (2 * (10 - (k' + 1)) + 1) / (denom : ℝ) :=
              div_le_div_of_nonneg_right hpLo (le_of_lt hdenom_posR)
          _ = t ^ (2 * idx + 1) / (denom : ℝ) := by rw [← hidx]
      linarith
    -- sHi' bound
    have hsHi' : oddLogSum (10 - k') t ≤ ((sHi + (pHi + denom - 1) / denom : Nat) : ℝ) / SCALE := by
      rw [hsum_step, Nat.cast_add sHi, add_div]
      have hceil : (pHi : ℝ) / (denom : ℝ) ≤ (((pHi + denom - 1) / denom : Nat) : ℝ) := by
        have h := mulDivCeil_real_ge pHi 1 denom hdenom_pos
        simpa [mulDivCeil] using h
      have hterm : t ^ (2 * idx + 1) / (denom : ℝ) ≤ (((pHi + denom - 1) / denom : Nat) : ℝ) / SCALE := by
        calc t ^ (2 * idx + 1) / (denom : ℝ)
            = t ^ (2 * (10 - (k' + 1)) + 1) / (denom : ℝ) := by rw [← hidx]
          _ ≤ ((pHi : ℝ) / SCALE) / (denom : ℝ) :=
              div_le_div_of_nonneg_right hpHi (le_of_lt hdenom_posR)
          _ = ((pHi : ℝ) / (denom : ℝ)) / SCALE := by ring
          _ ≤ (((pHi + denom - 1) / denom : Nat) : ℝ) / SCALE :=
              div_le_div_of_nonneg_right hceil (le_of_lt hSpos)
      linarith
    -- pLo' bound
    have hpLo' : (mulDivFloor pLo t2Lo SCALE : ℝ) / SCALE ≤ t ^ (2 * (10 - k') + 1) := by
      have hexp : 2 * (10 - k') + 1 = (2 * (10 - (k' + 1)) + 1) + 2 := by omega
      rw [hexp, pow_add]
      have h1 := mulDivFloor_real_le pLo t2Lo SCALE hSposN
      have h2 : (mulDivFloor pLo t2Lo SCALE : ℝ) / SCALE ≤ ((pLo : ℝ) / SCALE) * ((t2Lo : ℝ) / SCALE) := by
        calc (mulDivFloor pLo t2Lo SCALE : ℝ) / SCALE
            ≤ ((pLo : ℝ) * (t2Lo : ℝ) / SCALE) / SCALE :=
              div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
          _ = ((pLo : ℝ) / SCALE) * ((t2Lo : ℝ) / SCALE) := by ring
      have h3 : ((pLo : ℝ) / SCALE) * ((t2Lo : ℝ) / SCALE) ≤ t ^ (2 * (10 - (k' + 1)) + 1) * t ^ 2 := by
        apply mul_le_mul hpLo ht2Lo (by positivity) (by positivity)
      exact le_trans h2 h3
    -- pHi' bound
    have hpHi' : t ^ (2 * (10 - k') + 1) ≤ (mulDivCeil pHi t2Hi SCALE : ℝ) / SCALE := by
      have hexp : 2 * (10 - k') + 1 = (2 * (10 - (k' + 1)) + 1) + 2 := by omega
      rw [hexp, pow_add]
      have h1 := mulDivCeil_real_ge pHi t2Hi SCALE hSposN
      have h2 : ((pHi : ℝ) / SCALE) * ((t2Hi : ℝ) / SCALE) ≤ (mulDivCeil pHi t2Hi SCALE : ℝ) / SCALE := by
        calc ((pHi : ℝ) / SCALE) * ((t2Hi : ℝ) / SCALE)
            = ((pHi : ℝ) * (t2Hi : ℝ) / SCALE) / SCALE := by ring
          _ ≤ (mulDivCeil pHi t2Hi SCALE : ℝ) / SCALE :=
              div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
      have h3 : t ^ (2 * (10 - (k' + 1)) + 1) * t ^ 2 ≤ ((pHi : ℝ) / SCALE) * ((t2Hi : ℝ) / SCALE) := by
        apply mul_le_mul hpHi ht2Hi (by positivity) (by positivity)
      exact le_trans h3 h2
    simpa [lnReducedAux, idx, denom] using ih hk' _ _ _ _ hpLo' hpHi' hsLo' hsHi'

/-- Real-analysis soundness of `lnReduced`: for any rational `num / den ∈ [1/2, 2]`,
    `[lo/SCALE, hi/SCALE]` encloses `Real.log (num / den)`. -/
theorem lnReduced_sound (num den : Nat)
    (hden : 0 < den) (hlo : den ≤ 2 * num) (hhi : num ≤ 2 * den) :
    ((lnReduced num den).lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((lnReduced num den).hi : ℝ) / (SCALE : ℝ) := by
  have hnum : 0 < num := by omega
  have hguard : (num == 0 || den == 0 || num * 2 < den || num > den * 2) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hSposN : 0 < SCALE := by norm_num [SCALE]
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have htDenPos : 0 < num + den := by omega
  have htDenPosR : (0 : ℝ) < (num + den : Nat) := Nat.cast_pos.mpr htDenPos
  set signNeg := decide (num < den)
  set tNum := if signNeg then den - num else num - den
  set tDen := num + den
  set t : ℝ := (tNum : ℝ) / (tDen : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 3 := by
    rw [div_le_div_iff₀ htDenPosR (by norm_num : (0 : ℝ) < 3)]
    have hnat : 3 * tNum ≤ tDen := by
      simp only [tNum, tDen, signNeg]
      split <;> omega
    have hreal : ((3 * tNum : Nat) : ℝ) ≤ (tDen : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  set tLo := mulDivFloor tNum SCALE tDen
  set tHi := mulDivCeil tNum SCALE tDen
  set t2Lo := mulDivFloor tLo tLo SCALE
  set t2Hi := mulDivCeil tHi tHi SCALE
  have htLo : (tLo : ℝ) / SCALE ≤ t := by
    have h := mulDivFloor_real_le tNum SCALE tDen htDenPos
    calc (tLo : ℝ) / SCALE
        ≤ ((tNum : ℝ) * (SCALE : ℝ) / (tDen : ℝ)) / SCALE :=
          div_le_div_of_nonneg_right h (le_of_lt hSpos)
      _ = t := by dsimp only [t]; field_simp [ne_of_gt hSpos]; ring
  have htHi : t ≤ (tHi : ℝ) / SCALE := by
    have h := mulDivCeil_real_ge tNum SCALE tDen htDenPos
    calc t = ((tNum : ℝ) * (SCALE : ℝ) / (tDen : ℝ)) / SCALE := by
          dsimp only [t]; field_simp [ne_of_gt hSpos]; ring
      _ ≤ (tHi : ℝ) / SCALE := div_le_div_of_nonneg_right h (le_of_lt hSpos)
  have ht2Lo : (t2Lo : ℝ) / SCALE ≤ t ^ 2 := by
    have h := mulDivFloor_real_le tLo tLo SCALE hSposN
    calc (t2Lo : ℝ) / SCALE
        ≤ ((tLo : ℝ) * (tLo : ℝ) / SCALE) / SCALE := div_le_div_of_nonneg_right h (le_of_lt hSpos)
      _ = ((tLo : ℝ) / SCALE) * ((tLo : ℝ) / SCALE) := by ring
      _ ≤ t * t := mul_le_mul htLo htLo (by positivity) ht0
      _ = t ^ 2 := by ring
  have ht2Hi : t ^ 2 ≤ (t2Hi : ℝ) / SCALE := by
    have h := mulDivCeil_real_ge tHi tHi SCALE hSposN
    calc t ^ 2 = t * t := by ring
      _ ≤ ((tHi : ℝ) / SCALE) * ((tHi : ℝ) / SCALE) := mul_le_mul htHi htHi ht0 (by positivity)
      _ = ((tHi : ℝ) * (tHi : ℝ) / SCALE) / SCALE := by ring
      _ ≤ (t2Hi : ℝ) / SCALE := div_le_div_of_nonneg_right h (le_of_lt hSpos)
  have haux := lnReducedAux_sound 10 le_rfl t ht0 tLo tHi t2Lo t2Hi 0 0 ht2Lo ht2Hi
    (by simpa using htLo) (by simpa using htHi) (by simp [oddLogSum]) (by simp [oddLogSum])
  have hlog := log_ratio_bounds t ht0 ht1
  set res := lnReducedAux 10 tLo tHi t2Lo t2Hi 0 0
  set err := res.2.2 / 8 + 2
  have herr : t ^ 21 / 8 ≤ (err : ℝ) / SCALE := by
    have hdiv8 : (res.2.2 : ℝ) / 8 ≤ (err : ℝ) := by
      have h8 : res.2.2 ≤ 8 * (res.2.2 / 8 + 2) := by omega
      have h8R : (res.2.2 : ℝ) ≤ 8 * (err : ℝ) := by exact_mod_cast h8
      linarith
    calc t ^ 21 / 8
        ≤ ((res.2.2 : ℝ) / SCALE) / 8 := div_le_div_of_nonneg_right haux.2.2 (by norm_num)
      _ = ((res.2.2 : ℝ) / 8) / SCALE := by ring
      _ ≤ (err : ℝ) / SCALE := div_le_div_of_nonneg_right hdiv8 (le_of_lt hSpos)
  have hmagLo : ((Int.ofNat (2 * res.1) : Int) : ℝ) / SCALE ≤ Real.log ((1 + t) / (1 - t)) := by
    have h1 : ((Int.ofNat (2 * res.1) : Int) : ℝ) / SCALE = 2 * ((res.1 : ℝ) / SCALE) := by
      rw [Int.ofNat_eq_coe, Int.cast_natCast]
      push_cast
      ring
    rw [h1]
    linarith [haux.1, hlog.1]
  have hmagHi : Real.log ((1 + t) / (1 - t)) ≤ ((Int.ofNat (2 * res.2.1 + err) : Int) : ℝ) / SCALE := by
    have h1 : ((Int.ofNat (2 * res.2.1 + err) : Int) : ℝ) / SCALE =
        2 * ((res.2.1 : ℝ) / SCALE) + (err : ℝ) / SCALE := by
      rw [Int.ofNat_eq_coe, Int.cast_natCast]
      push_cast
      ring
    rw [h1]
    linarith [haux.2.1, hlog.2, herr]
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hln_unfold : lnReduced num den =
      if signNeg then ⟨-Int.ofNat (2 * res.2.1 + err), -Int.ofNat (2 * res.1)⟩
      else ⟨Int.ofNat (2 * res.1), Int.ofNat (2 * res.2.1 + err)⟩ := by
    unfold lnReduced
    rw [hguard]
    rfl
  rw [hln_unfold]
  by_cases hlt : num < den
  · have hsn : signNeg = true := decide_eq_true hlt
    have ht_eq : (1 + t) / (1 - t) = (den : ℝ) / (num : ℝ) := by
      have htNum_eq : (tNum : ℝ) = (den : ℝ) - (num : ℝ) := by
        simp only [tNum, hsn, ↓reduceIte]
        rw [Nat.cast_sub (le_of_lt hlt)]
      have htDen_eq : (tDen : ℝ) = (num : ℝ) + (den : ℝ) := by
        simp [tDen]
      have hsum_ne : (num : ℝ) + (den : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have h1mt : 1 - t = 2 * (num : ℝ) / ((num : ℝ) + (den : ℝ)) := by
        simp only [t, htNum_eq, htDen_eq]
        field_simp [hsum_ne]
        ring
      have h1pt : 1 + t = 2 * (den : ℝ) / ((num : ℝ) + (den : ℝ)) := by
        simp only [t, htNum_eq, htDen_eq]
        field_simp [hsum_ne]
        ring
      rw [h1pt, h1mt]
      field_simp [hsum_ne, ne_of_gt hnumR]
      ring
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) = -Real.log ((1 + t) / (1 - t)) := by
      rw [ht_eq, Real.log_div (ne_of_gt hnumR) (ne_of_gt hdenR),
          Real.log_div (ne_of_gt hdenR) (ne_of_gt hnumR)]
      ring
    simp only [hsn, ↓reduceIte, Int.cast_neg, neg_div]
    rw [hlog_eq]
    exact ⟨neg_le_neg hmagHi, neg_le_neg hmagLo⟩
  · have hsn : signNeg = false := decide_eq_false hlt
    have hge : den ≤ num := Nat.le_of_not_lt hlt
    have ht_eq : (1 + t) / (1 - t) = (num : ℝ) / (den : ℝ) := by
      have htNum_eq : (tNum : ℝ) = (num : ℝ) - (den : ℝ) := by
        simp only [tNum, hsn, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hge]
      have htDen_eq : (tDen : ℝ) = (num : ℝ) + (den : ℝ) := by
        simp [tDen]
      simp only [t, htNum_eq, htDen_eq]
      field_simp [ne_of_gt hdenR, ne_of_gt (by linarith : (0 : ℝ) < (num : ℝ) + (den : ℝ))]
      ring
    simp only [hsn, Bool.false_eq_true, ↓reduceIte]
    rw [← ht_eq]
    exact ⟨hmagLo, hmagHi⟩

/-- Real-analysis soundness of the precomputed constant `LN2_I` for `Real.log 2`. -/
theorem ln2_sound :
    (LN2_I.lo : ℝ) / (SCALE : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (LN2_I.hi : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hred := lnReduced_sound 2 1 (by omega) (by omega) (by omega)
  have henc := ln2_enclosure_sound
  have hlo : (LN2_I.lo : ℝ) ≤ ((lnReduced 2 1).lo : ℝ) := Int.cast_le.mpr henc.1
  have hhi : ((lnReduced 2 1).hi : ℝ) ≤ (LN2_I.hi : ℝ) := Int.cast_le.mpr henc.2
  have h2 : ((2 : Nat) : ℝ) / ((1 : Nat) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2] at hred
  constructor
  · exact le_trans (div_le_div_of_nonneg_right hlo (le_of_lt hSpos)) hred.1
  · exact le_trans hred.2 (div_le_div_of_nonneg_right hhi (le_of_lt hSpos))

-- ============================================================================
-- 4. STRIDE REDUCTION AND `lnRatio_sound`, `negHUpper_sound`, `mulNegXUpper_sound`
-- ============================================================================

private lemma reduceStride_sound (stride pow2 : Nat) (hpow : pow2 = 2 ^ stride)
    (fuel n d : Nat) (m : Int) (hn : 0 < n) (hd : 0 < d) :
    let res := reduceStride stride pow2 fuel n d m
    0 < res.1 ∧ 0 < res.2.1 ∧
    ((n : ℝ) / (d : ℝ)) * (2 : ℝ) ^ m = ((res.1 : ℝ) / (res.2.1 : ℝ)) * (2 : ℝ) ^ res.2.2 := by
  induction fuel generalizing n d m with
  | zero =>
    simp [reduceStride, hn, hd]
  | succ f ih =>
    have hpow_pos : 0 < pow2 := by rw [hpow]; positivity
    have hpowR : (pow2 : ℝ) = (2 : ℝ) ^ stride := by rw [hpow]; norm_cast
    unfold reduceStride
    split_ifs with h1 h2
    · have hih := ih n (d * pow2) (m + Int.ofNat stride) hn (Nat.mul_pos hd hpow_pos)
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [← hih.2.2]
      rw [Nat.cast_mul, hpowR, Int.ofNat_eq_coe, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have h2ne : (2 : ℝ) ^ stride ≠ 0 := by positivity
      field_simp [h2ne]
      ring
    · have hih := ih (n * pow2) d (m - Int.ofNat stride) (Nat.mul_pos hn hpow_pos) hd
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [← hih.2.2]
      rw [Nat.cast_mul, hpowR, Int.ofNat_eq_coe, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have h2ne : (2 : ℝ) ^ stride ≠ 0 := by positivity
      field_simp [h2ne]
      ring
    · exact ⟨hn, hd, rfl⟩

private lemma reduceToUnit_sound (num den : Nat) (hnum : 0 < num) (hden : 0 < den) :
    let res := reduceToUnit num den
    0 < res.1 ∧ 0 < res.2.1 ∧
    (num : ℝ) / (den : ℝ) = ((res.1 : ℝ) / (res.2.1 : ℝ)) * (2 : ℝ) ^ res.2.2 := by
  unfold reduceToUnit
  have h1 := reduceStride_sound 32 4294967296 (by norm_num) 8 num den 0 hnum hden
  set r1 := reduceStride 32 4294967296 8 num den 0
  have h2 := reduceStride_sound 8 256 (by norm_num) 6 r1.1 r1.2.1 r1.2.2 h1.1 h1.2.1
  set r2 := reduceStride 8 256 6 r1.1 r1.2.1 r1.2.2
  have h3 := reduceStride_sound 2 4 (by norm_num) 6 r2.1 r2.2.1 r2.2.2 h2.1 h2.2.1
  set r3 := reduceStride 2 4 6 r2.1 r2.2.1 r2.2.2
  have h4 := reduceStride_sound 1 2 (by norm_num) 4 r3.1 r3.2.1 r3.2.2 h3.1 h3.2.1
  refine ⟨h4.1, h4.2.1, ?_⟩
  have hz : ((num : ℝ) / (den : ℝ)) * (2 : ℝ) ^ (0 : Int) = (num : ℝ) / (den : ℝ) := by simp
  rw [← hz, h1.2.2, h2.2.2, h3.2.2, h4.2.2]

private lemma scaleInt_sound (a : FixI) (x : ℝ) (k : Int)
    (hlo : (a.lo : ℝ) / (SCALE : ℝ) ≤ x) (hhi : x ≤ (a.hi : ℝ) / (SCALE : ℝ)) :
    ((a.scaleInt k).lo : ℝ) / (SCALE : ℝ) ≤ (k : ℝ) * x ∧
    (k : ℝ) * x ≤ ((a.scaleInt k).hi : ℝ) / (SCALE : ℝ) := by
  unfold FixI.scaleInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg.mpr hk
    simp only [Int.cast_mul]
    constructor
    · calc (a.lo : ℝ) * (k : ℝ) / (SCALE : ℝ) = (k : ℝ) * ((a.lo : ℝ) / SCALE) := by ring
        _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_left hlo hkR
    · calc (k : ℝ) * x ≤ (k : ℝ) * ((a.hi : ℝ) / SCALE) := mul_le_mul_of_nonneg_left hhi hkR
        _ = (a.hi : ℝ) * (k : ℝ) / (SCALE : ℝ) := by ring
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_lt (not_le.mp hk))
    simp only [Int.cast_mul]
    constructor
    · calc (a.hi : ℝ) * (k : ℝ) / (SCALE : ℝ) = (k : ℝ) * ((a.hi : ℝ) / SCALE) := by ring
        _ ≤ (k : ℝ) * x := mul_le_mul_of_nonpos_left hhi hkR
    · calc (k : ℝ) * x ≤ (k : ℝ) * ((a.lo : ℝ) / SCALE) := mul_le_mul_of_nonpos_left hlo hkR
        _ = (a.lo : ℝ) * (k : ℝ) / (SCALE : ℝ) := by ring

/-- Real-analysis soundness of `lnRatio`: whenever `reduceToUnit num den` lands in `[1/2, 2]`,
    `lnRatio num den` encloses `Real.log (num / den)`. -/
theorem lnRatio_sound (num den : Nat) (hnum : 0 < num) (hden : 0 < den)
    (hland : let r := reduceToUnit num den; r.2.1 ≤ 2 * r.1 ∧ r.1 ≤ 2 * r.2.1) :
    ((lnRatio num den).lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ ((lnRatio num den).hi : ℝ) / (SCALE : ℝ) := by
  have hunit := reduceToUnit_sound num den hnum hden
  set r := reduceToUnit num den
  have hred := lnReduced_sound r.1 r.2.1 hunit.2.1 hland.1 hland.2
  have hlog2 := scaleInt_sound LN2_I (Real.log 2) r.2.2 ln2_sound.1 ln2_sound.2
  have hpos1 : ((r.1 : ℝ) / (r.2.1 : ℝ)) ≠ 0 :=
    div_ne_zero (ne_of_gt (Nat.cast_pos.mpr hunit.1)) (ne_of_gt (Nat.cast_pos.mpr hunit.2.1))
  have hpos2 : (2 : ℝ) ^ r.2.2 ≠ 0 := by positivity
  have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
      Real.log ((r.1 : ℝ) / (r.2.1 : ℝ)) + (r.2.2 : ℝ) * Real.log 2 := by
    rw [hunit.2.2, Real.log_mul hpos1 hpos2, Real.log_zpow]
  have hunf : lnRatio num den = (lnReduced r.1 r.2.1).add (LN2_I.scaleInt r.2.2) := rfl
  rw [hunf, hlog_eq]
  simp only [FixI.add, Int.cast_add, add_div]
  exact ⟨add_le_add hred.1 hlog2.1, add_le_add hred.2 hlog2.2⟩

/-- Checked rational log reduction: returns `none` whenever `reduceToUnit num den`
    does not land inside `[1/2, 2]`, eliminating any finite fallback unsoundness. -/
def inReducedRange (num den : Nat) : Bool :=
  decide (0 < num ∧ 0 < den ∧ den ≤ 2 * num ∧ num ≤ 2 * den)

def lnRatioChecked (num den : Nat) : Option FixI :=
  let r := reduceToUnit num den
  if inReducedRange r.1 r.2.1 then
    some ((lnReduced r.1 r.2.1).add (LN2_I.scaleInt r.2.2))
  else
    none

/-- Unconditional soundness of `lnRatioChecked`: if `lnRatioChecked num den = some fi`,
    then `fi` provably encloses `Real.log (num / den)` with NO external range hypothesis! -/
theorem lnRatioChecked_sound (num den : Nat) (hnum : 0 < num) (hden : 0 < den)
    (fi : FixI) (hchk : lnRatioChecked num den = some fi) :
    (fi.lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (fi.hi : ℝ) / (SCALE : ℝ) := by
  unfold lnRatioChecked at hchk
  set r := reduceToUnit num den
  by_cases hr : inReducedRange r.1 r.2.1 = true
  · rw [if_pos hr] at hchk
    injection hchk with hfi
    rw [← hfi]
    unfold inReducedRange at hr
    simp only [decide_eq_true_eq] at hr
    exact lnRatio_sound num den hnum hden ⟨hr.2.2.1, hr.2.2.2⟩
  · rw [if_neg hr] at hchk
    cases hchk

/-- Real-analysis soundness of `negHUpper`: for `x ∈ [0, 1]` whose reduced numerator/denominator
    ratios land in `[1/2, 2]`, `negBinEntropy (x.num / x.den) ≤ negHUpper x / SCALE`. -/
theorem negHUpper_sound (x : Q)
    (hx0 : 0 ≤ (x.num : ℝ) / (x.den : ℝ))
    (hx1 : (x.num : ℝ) / (x.den : ℝ) ≤ 1)
    (hlandX : x.num ≠ 0 →
      let r := reduceToUnit x.num.natAbs x.den; r.2.1 ≤ 2 * r.1 ∧ r.1 ≤ 2 * r.2.1)
    (hland1X : ¬ x.eqBool (Q.ofNat 1) →
      let oneM := (Q.ofNat 1).sub x
      let r := reduceToUnit oneM.num.natAbs oneM.den; r.2.1 ≤ 2 * r.1 ∧ r.1 ≤ 2 * r.2.1) :
    negBinEntropy ((x.num : ℝ) / (x.den : ℝ)) ≤ (negHUpper x : ℝ) / (SCALE : ℝ) := by
  have hdenPosR : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hxnum_nn : 0 ≤ x.num := by
    have hmul : (0 : ℝ) ≤ (x.num : ℝ) := by
      have := mul_nonneg hx0 (le_of_lt hdenPosR)
      rwa [div_mul_cancel₀ _ (ne_of_gt hdenPosR)] at this
    exact_mod_cast hmul
  have hxnum_le : x.num ≤ Int.ofNat x.den := by
    have hmul : (x.num : ℝ) ≤ (x.den : ℝ) := by
      have := mul_le_mul_of_nonneg_right hx1 (le_of_lt hdenPosR)
      rwa [div_mul_cancel₀ _ (ne_of_gt hdenPosR), one_mul] at this
    exact_mod_cast hmul
  unfold negHUpper
  by_cases hzero : x.num == 0 || x.eqBool (Q.ofNat 1)
  · rw [if_pos hzero]
    simp only [Int.cast_zero, zero_div]
    rcases Bool.or_eq_true_iff.mp hzero with h0 | h1
    · have hx0' : x.num = 0 := beq_iff_eq.mp h0
      simp [negBinEntropy, hx0']
    · have h1' : x.num * Int.ofNat 1 = 1 * Int.ofNat x.den := by
        simpa [Q.eqBool, Q.ofNat] using h1
      have h1'' : x.num = (x.den : Int) := by
        simp only [Int.ofNat_eq_coe, Nat.cast_one, mul_one, one_mul] at h1'
        exact h1'
      have hx1' : (x.num : ℝ) / (x.den : ℝ) = 1 := by
        have : (x.num : ℝ) = (x.den : ℝ) := by rw [h1'', Int.cast_natCast]
        rw [this, div_self (ne_of_gt hdenPosR)]
      simp [negBinEntropy, hx1']
  · rw [if_neg hzero]
    have hnot0 : x.num ≠ 0 := by
      intro h; apply hzero; simp [h]
    have hnot1 : ¬ x.eqBool (Q.ofNat 1) = true := by
      intro h; apply hzero; simp [h]
    have hxnum_pos : 0 < x.num := lt_of_le_of_ne hxnum_nn (Ne.symm hnot0)
    have hxnum_lt : x.num < Int.ofNat x.den := by
      apply lt_of_le_of_ne hxnum_le
      intro heq
      apply hnot1
      simp only [Q.eqBool, Q.ofNat, decide_eq_true_eq, Int.ofNat_eq_coe, Nat.cast_one, mul_one, one_mul]
      simpa [Int.ofNat_eq_coe] using heq
    set lxHi := (lnQ x).hi
    set oneM := (Q.ofNat 1).sub x
    set l1Hi := (lnQ oneM).hi
    by_cases hguard : lxHi > 0 || l1Hi > 0
    · rw [if_pos hguard]
      have hscale : (SCALE_I : ℝ) / (SCALE : ℝ) = 1 := by norm_num [SCALE_I, SCALE]
      rw [hscale]
      have hlog1 : Real.log ((x.num : ℝ) / (x.den : ℝ)) ≤ 0 :=
        Real.log_nonpos hx0 hx1
      have hlog2 : Real.log (1 - (x.num : ℝ) / (x.den : ℝ)) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith)
      have hneg : negBinEntropy ((x.num : ℝ) / (x.den : ℝ)) ≤ 0 := by
        unfold negBinEntropy
        nlinarith
      linarith
    · rw [if_neg hguard]
      have hlx_le : lxHi ≤ 0 := by
        by_contra h; push_neg at h; apply hguard; simp [h]
      have hl1_le : l1Hi ≤ 0 := by
        by_contra h; push_neg at h; apply hguard; simp [h]
      -- x log upper bound
      have hxNat_pos : 0 < x.num.natAbs := Int.natAbs_pos.mpr hnot0
      have hx_cast : (x.num.natAbs : ℝ) = (x.num : ℝ) := by
        have h : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg hxnum_nn
        rw [← Int.cast_natCast x.num.natAbs, h]
      have hlnX := (lnRatio_sound x.num.natAbs x.den hxNat_pos x.den_pos (hlandX hnot0)).2
      rw [hx_cast] at hlnX
      -- oneM log upper bound
      have honeM_num : oneM.num = Int.ofNat x.den - x.num := by
        simp [oneM, Q.sub, Q.ofNat]
      have honeM_den : oneM.den = x.den := by
        simp [oneM, Q.sub, Q.ofNat]
      have honeM_pos : 0 < oneM.num := by omega
      have honeM_natPos : 0 < oneM.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt honeM_pos)
      have honeM_cast : (oneM.num.natAbs : ℝ) = (x.den : ℝ) - (x.num : ℝ) := by
        have h1 : (oneM.num.natAbs : Int) = oneM.num := Int.natAbs_of_nonneg (le_of_lt honeM_pos)
        have h2 : (oneM.num : ℝ) = (x.den : ℝ) - (x.num : ℝ) := by
          rw [honeM_num, Int.ofNat_eq_coe, Int.cast_sub, Int.cast_natCast]
        rw [← Int.cast_natCast oneM.num.natAbs, h1, h2]
      have honeM_ratio : (oneM.num.natAbs : ℝ) / (oneM.den : ℝ) = 1 - (x.num : ℝ) / (x.den : ℝ) := by
        rw [honeM_cast, honeM_den]
        field_simp [ne_of_gt hdenPosR]
      have hln1X := (lnRatio_sound oneM.num.natAbs oneM.den honeM_natPos oneM.den_pos (hland1X hnot1)).2
      rw [honeM_ratio] at hln1X
      -- floor bounds
      have hlx_neg : -(lxHi.natAbs : ℝ) = (lxHi : ℝ) := by
        have h : -(lxHi.natAbs : Int) = lxHi := by omega
        rw [← Int.cast_natCast lxHi.natAbs, ← Int.cast_neg, h]
      have hl1_neg : -(l1Hi.natAbs : ℝ) = (l1Hi : ℝ) := by
        have h : -(l1Hi.natAbs : Int) = l1Hi := by omega
        rw [← Int.cast_natCast l1Hi.natAbs, ← Int.cast_neg, h]
      have ht1 : (mulDivFloor x.num.natAbs lxHi.natAbs x.den : ℝ) ≤
          ((x.num : ℝ) / (x.den : ℝ)) * (lxHi.natAbs : ℝ) := by
        have h := mulDivFloor_real_le x.num.natAbs lxHi.natAbs x.den x.den_pos
        rw [hx_cast] at h
        linarith [show (x.num : ℝ) * (lxHi.natAbs : ℝ) / (x.den : ℝ) =
          ((x.num : ℝ) / (x.den : ℝ)) * (lxHi.natAbs : ℝ) by ring]
      have ht2 : (mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den : ℝ) ≤
          (1 - (x.num : ℝ) / (x.den : ℝ)) * (l1Hi.natAbs : ℝ) := by
        have h := mulDivFloor_real_le oneM.num.natAbs l1Hi.natAbs oneM.den oneM.den_pos
        rw [← honeM_ratio]
        linarith [show (oneM.num.natAbs : ℝ) * (l1Hi.natAbs : ℝ) / (oneM.den : ℝ) =
          ((oneM.num.natAbs : ℝ) / (oneM.den : ℝ)) * (l1Hi.natAbs : ℝ) by ring]
      have hpart1 : ((x.num : ℝ) / (x.den : ℝ)) * Real.log ((x.num : ℝ) / (x.den : ℝ)) ≤
          -(mulDivFloor x.num.natAbs lxHi.natAbs x.den : ℝ) / (SCALE : ℝ) := by
        calc ((x.num : ℝ) / (x.den : ℝ)) * Real.log ((x.num : ℝ) / (x.den : ℝ))
            ≤ ((x.num : ℝ) / (x.den : ℝ)) * ((lxHi : ℝ) / (SCALE : ℝ)) :=
              mul_le_mul_of_nonneg_left hlnX hx0
          _ = -(((x.num : ℝ) / (x.den : ℝ)) * (lxHi.natAbs : ℝ)) / (SCALE : ℝ) := by
              rw [← hlx_neg]; ring
          _ ≤ -(mulDivFloor x.num.natAbs lxHi.natAbs x.den : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (neg_le_neg ht1) (le_of_lt hSpos)
      have hpart2 : (1 - (x.num : ℝ) / (x.den : ℝ)) * Real.log (1 - (x.num : ℝ) / (x.den : ℝ)) ≤
          -(mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den : ℝ) / (SCALE : ℝ) := by
        calc (1 - (x.num : ℝ) / (x.den : ℝ)) * Real.log (1 - (x.num : ℝ) / (x.den : ℝ))
            ≤ (1 - (x.num : ℝ) / (x.den : ℝ)) * ((l1Hi : ℝ) / (SCALE : ℝ)) :=
              mul_le_mul_of_nonneg_left hln1X (by linarith)
          _ = -((1 - (x.num : ℝ) / (x.den : ℝ)) * (l1Hi.natAbs : ℝ)) / (SCALE : ℝ) := by
              rw [← hl1_neg]; ring
          _ ≤ -(mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (neg_le_neg ht2) (le_of_lt hSpos)
      have hrhs : ((Int.neg (Int.ofNat (mulDivFloor x.num.natAbs lxHi.natAbs x.den) +
          Int.ofNat (mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den)) : Int) : ℝ) / (SCALE : ℝ) =
          -(mulDivFloor x.num.natAbs lxHi.natAbs x.den : ℝ) / (SCALE : ℝ) +
          -(mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den : ℝ) / (SCALE : ℝ) := by
        change ((-(Int.ofNat (mulDivFloor x.num.natAbs lxHi.natAbs x.den) +
          Int.ofNat (mulDivFloor oneM.num.natAbs l1Hi.natAbs oneM.den)) : Int) : ℝ) / (SCALE : ℝ) = _
        simp only [Int.ofNat_eq_coe, Int.cast_neg, Int.cast_add, Int.cast_natCast]
        ring
      rw [negBinEntropy, hrhs]
      exact add_le_add hpart1 hpart2

/-- Real-analysis soundness of `mulNegXUpper`: for `x ≥ 0` and any `val : Int`,
    `- (x.num / x.den) * (val / SCALE) ≤ mulNegXUpper x val / SCALE`. -/
theorem mulNegXUpper_sound (x : Q) (hx : 0 ≤ x.num) (val : Int) :
    -((x.num : ℝ) / (x.den : ℝ)) * ((val : ℝ) / (SCALE : ℝ)) ≤
    (mulNegXUpper x val : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hx_cast : (x.num.natAbs : ℝ) = (x.num : ℝ) := by
    have h : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg hx
    rw [← Int.cast_natCast x.num.natAbs, h]
  unfold mulNegXUpper
  by_cases h0 : x.num == 0 || val == 0
  · rw [if_pos h0]
    rcases Bool.or_eq_true_iff.mp h0 with hx0 | hv0
    · have : x.num = 0 := beq_iff_eq.mp hx0
      simp [this]
    · have : val = 0 := beq_iff_eq.mp hv0
      simp [this]
  · rw [if_neg h0]
    have hval_ne : val ≠ 0 := by intro h; apply h0; simp [h]
    by_cases hv : val > 0
    · rw [if_pos hv]
      have hv_cast : (val.natAbs : ℝ) = (val : ℝ) := by
        have h : (val.natAbs : Int) = val := Int.natAbs_of_nonneg (le_of_lt hv)
        rw [← Int.cast_natCast val.natAbs, h]
      have hfl := mulDivFloor_real_le x.num.natAbs val.natAbs x.den x.den_pos
      rw [hx_cast, hv_cast] at hfl
      have hrhs : ((Int.neg (Int.ofNat (mulDivFloor x.num.natAbs val.natAbs x.den)) : Int) : ℝ) /
          (SCALE : ℝ) = -(mulDivFloor x.num.natAbs val.natAbs x.den : ℝ) / (SCALE : ℝ) := by
        change ((-(Int.ofNat (mulDivFloor x.num.natAbs val.natAbs x.den)) : Int) : ℝ) / (SCALE : ℝ) = _
        simp only [Int.ofNat_eq_coe, Int.cast_neg, Int.cast_natCast]
      rw [hrhs]
      calc -((x.num : ℝ) / (x.den : ℝ)) * ((val : ℝ) / (SCALE : ℝ))
          = -((x.num : ℝ) * (val : ℝ) / (x.den : ℝ)) / (SCALE : ℝ) := by ring
        _ ≤ -(mulDivFloor x.num.natAbs val.natAbs x.den : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (neg_le_neg hfl) (le_of_lt hSpos)
    · rw [if_neg hv]
      have hv_neg : val < 0 := lt_of_le_of_ne (not_lt.mp hv) hval_ne
      have hv_cast : (val.natAbs : ℝ) = -(val : ℝ) := by
        have h : (val.natAbs : Int) = -val := by omega
        rw [← Int.cast_natCast val.natAbs, h, Int.cast_neg]
      have hcl := mulDivCeil_real_ge x.num.natAbs val.natAbs x.den x.den_pos
      rw [hx_cast, hv_cast] at hcl
      have hrhs : ((Int.ofNat (mulDivCeil x.num.natAbs val.natAbs x.den) : Int) : ℝ) / (SCALE : ℝ) =
          (mulDivCeil x.num.natAbs val.natAbs x.den : ℝ) / (SCALE : ℝ) := by
        simp only [Int.ofNat_eq_coe, Int.cast_natCast]
      rw [hrhs]
      calc -((x.num : ℝ) / (x.den : ℝ)) * ((val : ℝ) / (SCALE : ℝ))
          = ((x.num : ℝ) * (-(val : ℝ)) / (x.den : ℝ)) / (SCALE : ℝ) := by ring
        _ ≤ (mulDivCeil x.num.natAbs val.natAbs x.den : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right hcl (le_of_lt hSpos)

-- ============================================================================
-- 5. ELEMENTARY EXPONENTIAL LOWER BOUNDS & BINOMIAL ENTROPY LOWER BOUND
-- ============================================================================

/-- Elementary exponential lower bound for Metric TSP `K_1` union bound: `u^5 / 120 ≤ exp(u)`. -/
theorem exp_ge_pow5_div_120 (u : ℝ) (hu : 0 ≤ u) : u ^ 5 / 120 ≤ Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg hu 6
  have hterm : u ^ 5 / (Nat.factorial 5 : ℝ) ≤ ∑ i ∈ Finset.range 6, u ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
    · intro i _
      positivity
    · simp
  have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at hterm
  exact le_trans hterm hsum

/-- Elementary exponential lower bound for ATSP `K_1` union bound: `u^3 / 6 ≤ exp(u)`. -/
theorem exp_ge_pow3_div_6 (u : ℝ) (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  have hterm : u ^ 3 / (Nat.factorial 3 : ℝ) ≤ ∑ i ∈ Finset.range 4, u ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
    · intro i _
      positivity
    · simp
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hterm
  exact le_trans hterm hsum

private lemma binom_term_step (N a k : Nat) (hN : 1 ≤ N) (ha : 0 < a) (haN : a < N) (hk : k < N) :
    let p : ℝ := (a : ℝ) / (N : ℝ)
    let f : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (N - j) * (Nat.choose N j : ℝ)
    (k < a → f k ≤ f (k + 1)) ∧ (a ≤ k → f (k + 1) ≤ f k) := by
  intro p f
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr ha) hNR
  have h1p_eq : 1 - p = ((N - a : Nat) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (le_of_lt haN)]
    dsimp only [p]
    field_simp [ne_of_gt hNR]
  have h1p : 0 < 1 - p := by
    rw [h1p_eq]
    exact div_pos (Nat.cast_pos.mpr (by omega)) hNR
  have hchoose : ((k + 1 : Nat) : ℝ) * (Nat.choose N (k + 1) : ℝ) =
      ((N - k : Nat) : ℝ) * (Nat.choose N k : ℝ) := by
    have hnat : Nat.choose N (k + 1) * (k + 1) = Nat.choose N k * (N - k) :=
      Nat.choose_succ_right_eq N k
    have hcast : ((Nat.choose N (k + 1) * (k + 1) : Nat) : ℝ) =
        ((Nat.choose N k * (N - k) : Nat) : ℝ) := Nat.cast_inj.mpr hnat
    simp only [Nat.cast_mul] at hcast
    linarith
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hrel : f (k + 1) * ((k + 1 : Nat) : ℝ) * (1 - p) =
      f k * ((N - k : Nat) : ℝ) * p := by
    dsimp only [f]
    have hpow1p : (1 - p) ^ (N - (k + 1)) * (1 - p) = (1 - p) ^ (N - k) := by
      rw [hsub, pow_succ]
    calc p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) * (Nat.choose N (k + 1) : ℝ) *
            ((k + 1 : Nat) : ℝ) * (1 - p)
        = p ^ k * p * ((1 - p) ^ (N - (k + 1)) * (1 - p)) *
            (((k + 1 : Nat) : ℝ) * (Nat.choose N (k + 1) : ℝ)) := by rw [pow_succ]; ring
      _ = p ^ k * p * (1 - p) ^ (N - k) * (((N - k : Nat) : ℝ) * (Nat.choose N k : ℝ)) := by
            rw [hchoose, hpow1p]
      _ = p ^ k * (1 - p) ^ (N - k) * (Nat.choose N k : ℝ) * ((N - k : Nat) : ℝ) * p := by ring
  have hk1_pos : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hfk_nn : 0 ≤ f k := by dsimp only [f]; positivity
  constructor
  · intro hka
    have hcmp : ((k + 1 : Nat) : ℝ) * (1 - p) ≤ ((N - k : Nat) : ℝ) * p := by
      rw [h1p_eq]
      dsimp only [p]
      have hnat : (k + 1) * (N - a) ≤ (N - k) * a := by
        zify [le_of_lt haN, le_of_lt hk]
        nlinarith
      have hR : (((k + 1) * (N - a) : Nat) : ℝ) ≤ (((N - k) * a : Nat) : ℝ) :=
        Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul] at hR
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hR (le_of_lt hNR)
    have hprod : f k * (((k + 1 : Nat) : ℝ) * (1 - p)) ≤ f (k + 1) * (((k + 1 : Nat) : ℝ) * (1 - p)) := by
      calc f k * (((k + 1 : Nat) : ℝ) * (1 - p))
          ≤ f k * (((N - k : Nat) : ℝ) * p) := mul_le_mul_of_nonneg_left hcmp hfk_nn
        _ = f k * ((N - k : Nat) : ℝ) * p := by ring
        _ = f (k + 1) * ((k + 1 : Nat) : ℝ) * (1 - p) := hrel.symm
        _ = f (k + 1) * (((k + 1 : Nat) : ℝ) * (1 - p)) := by ring
    exact le_of_mul_le_mul_right hprod (mul_pos hk1_pos h1p)
  · intro hak
    have hcmp : ((N - k : Nat) : ℝ) * p ≤ ((k + 1 : Nat) : ℝ) * (1 - p) := by
      rw [h1p_eq]
      dsimp only [p]
      have hnat : (N - k) * a ≤ (k + 1) * (N - a) := by
        zify [le_of_lt haN, le_of_lt hk]
        nlinarith
      have hR : (((N - k) * a : Nat) : ℝ) ≤ (((k + 1) * (N - a) : Nat) : ℝ) :=
        Nat.cast_le.mpr hnat
      simp only [Nat.cast_mul] at hR
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hR (le_of_lt hNR)
    have hprod : f (k + 1) * (((k + 1 : Nat) : ℝ) * (1 - p)) ≤ f k * (((k + 1 : Nat) : ℝ) * (1 - p)) := by
      calc f (k + 1) * (((k + 1 : Nat) : ℝ) * (1 - p))
          = f (k + 1) * ((k + 1 : Nat) : ℝ) * (1 - p) := by ring
        _ = f k * ((N - k : Nat) : ℝ) * p := hrel
        _ = f k * (((N - k : Nat) : ℝ) * p) := by ring
        _ ≤ f k * (((k + 1 : Nat) : ℝ) * (1 - p)) := mul_le_mul_of_nonneg_left hcmp hfk_nn
    exact le_of_mul_le_mul_right hprod (mul_pos hk1_pos h1p)

/-- Binomial entropy lower bound for all `N ≥ 1` and `0 ≤ a ≤ N` (including both endpoints):
    `exp(N * H(a / N)) / (N + 1) ≤ Nat.choose N a`. -/
theorem binom_entropy_lower_bound (N a : Nat) (hN : 1 ≤ N) (ha : a ≤ N) :
    Real.exp ((N : ℝ) * (-(negBinEntropy ((a : ℝ) / (N : ℝ))))) / ((N : ℝ) + 1) ≤
    (Nat.choose N a : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.cast_zero, zero_div, negBinEntropy, zero_mul, Real.log_zero, sub_zero,
               Real.log_one, mul_zero, add_zero, neg_zero, Real.exp_zero, Nat.choose_zero_right,
               Nat.cast_one]
    rw [div_le_iff₀ hN1pos]
    linarith
  · by_cases haN : a = N
    · subst haN
      rw [div_self (ne_of_gt hNpos)]
      simp only [negBinEntropy, Real.log_one, mul_zero, sub_self, Real.log_zero, add_zero,
                 neg_zero, Real.exp_zero, Nat.choose_self, Nat.cast_one]
      rw [div_le_iff₀ hN1pos]
      linarith
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have ha_lt : a < N := lt_of_le_of_ne ha haN
      set p : ℝ := (a : ℝ) / (N : ℝ)
      set f : ℕ → ℝ := fun k => p ^ k * (1 - p) ^ (N - k) * (Nat.choose N k : ℝ)
      have hmax : ∀ k ≤ N, f k ≤ f a := by
        intro k hk
        by_cases hle : k ≤ a
        · obtain ⟨d, rfl⟩ : ∃ d, a = k + d := ⟨a - k, by omega⟩
          induction d with
          | zero => simp
          | succ d ih =>
            have hstep := (binom_term_step N (k + d + 1) (k + d) hN ha_pos ha_lt (by omega)).1 (by omega)
            have hih : f k ≤ f (k + d) := by
              -- Direct induction on distance from k up to a
              clear hstep ih
              have hup : ∀ m, m ≤ d → f k ≤ f (k + m) := by
                intro m
                induction m with
                | zero => intro _; simp
                | succ m' ihm' =>
                  intro hm'
                  have hs := (binom_term_step N (k + d + 1) (k + m') hN ha_pos ha_lt (by omega)).1 (by omega)
                  have hprev := ihm' (by omega)
                  have heq : k + (m' + 1) = (k + m') + 1 := by omega
                  rw [heq]
                  exact le_trans hprev hs
              exact hup d le_rfl
            have heq : k + (d + 1) = (k + d) + 1 := by omega
            rw [heq]
            exact le_trans hih hstep
        · have hlt : a < k := not_le.mp hle
          obtain ⟨d, rfl⟩ : ∃ d, k = a + d := ⟨k - a, by omega⟩
          have hdown : ∀ m, a + m ≤ N → f (a + m) ≤ f a := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m' ihm' =>
              intro hm'
              have hs := (binom_term_step N a (a + m') hN ha_pos ha_lt (by omega)).2 (by omega)
              have hprev := ihm' (by omega)
              have heq : a + (m' + 1) = (a + m') + 1 := by omega
              rw [heq]
              exact le_trans hs hprev
          exact hdown d hk
      have hsum1 : ∑ k ∈ Finset.range (N + 1), f k = 1 := by
        have hbin := add_pow p (1 - p) N
        rw [add_sub_cancel, one_pow] at hbin
        exact hbin.symm
      have hsum_le : (1 : ℝ) ≤ ((N : ℝ) + 1) * f a := by
        calc (1 : ℝ) = ∑ k ∈ Finset.range (N + 1), f k := hsum1.symm
          _ ≤ ∑ _k ∈ Finset.range (N + 1), f a := by
              apply Finset.sum_le_sum
              intro k hk
              exact hmax k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          _ = ((N : ℝ) + 1) * f a := by
              simp [Finset.sum_const, Finset.card_range]
      have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr ha_pos) hNpos
      have h1p_pos : 0 < 1 - p := by
        have : (a : ℝ) < (N : ℝ) := Nat.cast_lt.mpr ha_lt
        have : p < 1 := (div_lt_one hNpos).mpr this
        linarith
      have hexp_eq : Real.exp ((N : ℝ) * negBinEntropy p) = p ^ a * (1 - p) ^ (N - a) := by
        have harg : (N : ℝ) * negBinEntropy p =
            (a : ℝ) * Real.log p + ((N - a : Nat) : ℝ) * Real.log (1 - p) := by
          unfold negBinEntropy
          rw [Nat.cast_sub (le_of_lt ha_lt)]
          dsimp only [p]
          field_simp [ne_of_gt hNpos]
        rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log hp_pos, Real.exp_log h1p_pos]
      have hprod_eq : Real.exp ((N : ℝ) * (-(negBinEntropy p))) * (p ^ a * (1 - p) ^ (N - a)) = 1 := by
        rw [← hexp_eq, ← Real.exp_add]
        have : (N : ℝ) * -negBinEntropy p + (N : ℝ) * negBinEntropy p = 0 := by ring
        rw [this, Real.exp_zero]
      have hexp_pos : 0 < Real.exp ((N : ℝ) * (-(negBinEntropy p))) := Real.exp_pos _
      rw [div_le_iff₀ hN1pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hexp_pos)
      calc Real.exp ((N : ℝ) * -negBinEntropy p)
          = Real.exp ((N : ℝ) * -negBinEntropy p) * 1 := by ring
        _ ≤ Real.exp ((N : ℝ) * -negBinEntropy p) * (((N : ℝ) + 1) * f a) := hmul
        _ = (Real.exp ((N : ℝ) * -negBinEntropy p) * (p ^ a * (1 - p) ^ (N - a))) *
            ((Nat.choose N a : ℝ) * ((N : ℝ) + 1)) := by dsimp only [f]; ring
        _ = (Nat.choose N a : ℝ) * ((N : ℝ) + 1) := by rw [hprod_eq, one_mul]

end MathForgeTsp
