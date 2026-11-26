/-
  TspPhase3/RatKernel.lean
  Zero-dependency exact rational & directed-rounding integer arithmetic
  verified purely inside Lean 4's kernel (ZERO floats, ZERO native_decide, ZERO Nat.gcd in WHNF).
-/

namespace TspPhase3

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

/-- Fixed-point scale S = 10^9 (9 decimal digits; 7 orders of magnitude sharper than our 10^-2 box margin). -/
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

/-- Exact Taylor enclosure of ln(num/den) for num/den in [1/2, 2] using 10 odd terms (k = 0..9).
    For |t| <= 1/3, tail <= 2 * (1/3)^21 / (21 * 8/9) < 1.1 * 10^-11 << 10^-9. -/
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
  -- Explicit [1/2, 2] domain guard (returns huge conservative enclosure if ever called out of range).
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

/-- Literal precomputed enclosure of ln(2) in SCALE=10^9 units, certified ONCE in kernel! -/
def LN2_I : FixI := ⟨693147150, 693147220⟩

theorem ln2_enclosure_sound :
    LN2_I.lo ≤ (lnReduced 2 1).lo ∧ (lnReduced 2 1).hi ≤ LN2_I.hi := by decide

/-- Multi-stride power-of-2 reduction to [1/2, 2] (at most ~16 kernel steps even for 10^50 ratios). -/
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

def inReducedRange (num den : Nat) : Bool :=
  decide (0 < num ∧ 0 < den ∧ den ≤ 2 * num ∧ num ≤ 2 * den)

def lnRatioChecked (num den : Nat) : Option FixI :=
  let (n', d', m) := reduceToUnit num den
  if inReducedRange n' d' then
    some ((lnReduced n' d').add (LN2_I.scaleInt m))
  else
    none

def lnQChecked (q : Q) : Option FixI :=
  if q.num > 0 then lnRatioChecked q.num.natAbs q.den else none

def lnRatio (num den : Nat) : FixI :=
  let (n', d', m) := reduceToUnit num den
  (lnReduced n' d').add (LN2_I.scaleInt m)

def lnQ (q : Q) : FixI :=
  lnRatio q.num.natAbs q.den

/-- Checked upper bound on -H(x) = x ln x + (1-x) ln(1-x) in SCALE units for x in [0, 1].
    Returns `none` if x is outside [0, 1] or if any log reduction fails `inReducedRange`. -/
def negHUpperChecked (x : Q) : Option Int :=
  if x.num < 0 || !x.leBool (Q.ofNat 1) then none
  else if x.num == 0 || x.eqBool (Q.ofNat 1) then some 0
  else
    let oneM := (Q.ofNat 1).sub x
    match lnQChecked x, lnQChecked oneM with
    | some lx, some l1 =>
      if lx.hi > 0 || l1.hi > 0 then some SCALE_I
      else
        let t1 := Int.ofNat (mulDivFloor x.num.natAbs lx.hi.natAbs x.den)
        let t2 := Int.ofNat (mulDivFloor oneM.num.natAbs l1.hi.natAbs oneM.den)
        some (Int.neg (t1 + t2))
    | _, _ => none

/-- Upper bound on -H(x) = x ln x + (1-x) ln(1-x) in SCALE units for x in [0, 1].
    Includes explicit sign guard (returns conservative +SCALE_I if either log upper bound were positive). -/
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

end TspPhase3
