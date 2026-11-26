/-
  TspPhase3/Stage4A_Certs.lean
  Stage 4A: Pure Kernel Reflection MVP (ZERO `native_decide`, ZERO `sorry`).
  Verifies inside Lean 4's kernel:
    1. Exact quadtree coverage of Omega_bulk for Metric TSP 105/104 (72 boxes, 0 gaps)
    2. Directed-rounding Perron-Frobenius T*v <= lam*v + 4-corner Taylor ln bounds (all 72 boxes <= -1/100)
    3. Exact scaled-integer symbolic bivariate Laurent polynomial proof on 0 < xA + xB <= 1/100 (10_A, 9_A)
    4. Exhaustive 936-tour enumeration of Nagda App D.2 gadget (flat loop, pure Bool connectivity, c=10, s=10, f=6)
    5. Exhaustive 3-edge-path Graphic TSP lift (5 globally admissible patterns, odd>=3, even>=4)
    6. Exact 1D interval cover + PF + small-strip + KLS checker/contact audit for ATSP 66/65
    7. Exact final ratio comparisons: 105/104 > 107/106 > 111/110, 241/240 > 737/734 > 2639/2634 > 535/534, 66/65 > 75/74
-/
import TspPhase3.RatKernel
import TspPhase3.CertData105
import TspPhase3.CertDataAtsp66

namespace TspPhase3

-- ============================================================================
-- 1. QUADTREE COVERAGE FOR 105/104 (CLOSED BULK Omega_bulk)
-- ============================================================================

def delta0Q : Q := Q.pos 1 99
def upperSum105Q : Q := Q.pos 25 13

def hasBox105 (boxes : List BoxCert105) (a0 a1 b0 b1 : Q) : Bool :=
  boxes.any fun b =>
    b.xaLo.eqBool a0 && b.xaHi.eqBool a1 && b.xbLo.eqBool b0 && b.xbHi.eqBool b1

def verifyQuadNode105 (fuel : Nat) (boxes : List BoxCert105) (a0 a1 b0 b1 : Q) : Bool :=
  if b1.leBool a0 then true
  else if (a1.add b1).leBool delta0Q then true
  else if upperSum105Q.leBool (a0.add b0) then true
  else if hasBox105 boxes a0 a1 b0 b1 then true
  else match fuel with
    | 0 => false
    | f + 1 =>
      let am := a0.mid a1
      let bm := b0.mid b1
      verifyQuadNode105 f boxes a0 am b0 bm &&
      verifyQuadNode105 f boxes a0 am bm b1 &&
      verifyQuadNode105 f boxes am a1 b0 bm &&
      verifyQuadNode105 f boxes am a1 bm b1

def checkQuadtree105 : Bool :=
  verifyQuadNode105 10 boxes105 (Q.ofNat 0) (Q.ofNat 1) (Q.ofNat 0) (Q.ofNat 1)

-- ============================================================================
-- 2. ALL-VERTEX 0-1-0 TRANSFER MATRIX & 72-BOX CHECK FOR 105/104
-- ============================================================================

/-- Fixed-point vector scale W_SCALE = 10^24 (GMP arbitrary precision: zero intermediate rescaling). -/
def W_SCALE : Nat := 1000000000000000000000000

def mulRatCeilN (x n d : Nat) : Nat := (x * n + d - 1) / d

def stepCoN (w : Nat × Nat × Nat × Nat) (en ed cn cd ecn ecd : Nat) : Nat × Nat × Nat × Nat :=
  let (w0, w1, w2, w3) := w
  (w0 + mulRatCeilN w2 ecn ecd,
   mulRatCeilN w1 cn cd + mulRatCeilN w3 en ed,
   mulRatCeilN w1 cn cd,
   0)

def stepChN (w : Nat × Nat × Nat × Nat) (en ed un ud eun eud : Nat) : Nat × Nat × Nat × Nat :=
  let (w0, w1, w2, _w3) := w
  (w0 + mulRatCeilN w2 eun eud,
   mulRatCeilN w0 en ed + mulRatCeilN w1 un ud,
   mulRatCeilN w1 un ud,
   w0)

def maxRatio2 (n1 d1 n2 d2 : Nat) : Nat × Nat :=
  if n1 * d2 ≥ n2 * d1 then (n1, d1) else (n2, d2)

def seg9RevA : List Bool := [true, true, false, false, true, false, false, true, true]
def seg10RevA : List Bool := [true, true, false, false, false, false, false, false, true, true]

def applySegRev (w : Nat × Nat × Nat × Nat)
    (en ed cn cd ecn ecd uan uad euan euad ubn ubd eubn eubd : Nat) (revA : List Bool) :
    Nat × Nat × Nat × Nat :=
  let w0 := stepCoN w en ed cn cd ecn ecd
  revA.foldl (fun acc isA =>
    if isA then stepChN acc en ed uan uad euan euad
    else stepChN acc en ed ubn ubd eubn eubd
  ) w0

def upperLnLam105 (e c ua ub : Q) (v : Q × Q × Q × Q) : Option Int :=
  let en := e.num.natAbs; let ed := e.den
  let cn := c.num.natAbs; let cd := c.den
  let uan := ua.num.natAbs; let uad := ua.den
  let ubn := ub.num.natAbs; let ubd := ub.den
  let ecn := en * cn; let ecd := ed * cd
  let euan := en * uan; let euad := ed * uad
  let eubn := en * ubn; let eubd := ed * ubd
  let (v0, v1, v2, v3) := v
  let wInit := (
    mulDivCeil v0.num.natAbs W_SCALE v0.den,
    mulDivCeil v1.num.natAbs W_SCALE v1.den,
    mulDivCeil v2.num.natAbs W_SCALE v2.den,
    mulDivCeil v3.num.natAbs W_SCALE v3.den
  )
  let w1 := applySegRev wInit en ed cn cd ecn ecd uan uad euan euad ubn ubd eubn eubd seg9RevA
  let w2 := applySegRev w1 en ed cn cd ecn ecd uan uad euan euad ubn ubd eubn eubd seg9RevA
  let w3 := applySegRev w2 en ed cn cd ecn ecd uan uad euan euad ubn ubd eubn eubd seg10RevA
  let (mn01, md01) := maxRatio2 (w3.1 * v0.den) (W_SCALE * v0.num.natAbs) (w3.2.1 * v1.den) (W_SCALE * v1.num.natAbs)
  let (mn23, md23) := maxRatio2 (w3.2.2.1 * v2.den) (W_SCALE * v2.num.natAbs) (w3.2.2.2 * v3.den) (W_SCALE * v3.num.natAbs)
  let (mn, md) := maxRatio2 mn01 md01 mn23 md23
  match lnRatioChecked mn md with
  | some fi => some fi.hi
  | none => none

def checkOneBox105 (b : BoxCert105) : Bool :=
  let e2c := (b.e.mul b.e).mul b.c
  let paramsOk :=
    b.e.isPos && b.e.ltBool (Q.ofNat 1) &&
    b.c.isPos && e2c.leBool (Q.ofNat 1) &&
    b.ua0.isPos && b.ub0.isPos && b.ua1.isPos && b.ub1.isPos &&
    b.v0.1.isPos && b.v0.2.1.isPos && b.v0.2.2.1.isPos && b.v0.2.2.2.isPos &&
    b.v1.1.isPos && b.v1.2.1.isPos && b.v1.2.2.1.isPos && b.v1.2.2.2.isPos
  if !paramsOk then false
  else
    match upperLnLam105 b.e b.c b.ua0 b.ub0 b.v0,
          upperLnLam105 b.e b.c b.ua1 b.ub1 b.v1,
          lnQChecked e2c,
          lnQChecked (b.ua0.mul b.ub1),
          lnQChecked (b.ub0.mul b.ua1),
          negHUpperChecked b.xaLo,
          negHUpperChecked b.xaHi,
          negHUpperChecked b.xbLo,
          negHUpperChecked b.xbHi with
    | some l0, some l1, some fe2c, some fca, some fcb,
      some nhA0, some nhA1, some nhB0, some nhB1 =>
      let baseHi := l0 + l1 - 3 * fe2c.lo
      let margin := Int.neg (SCALE_I / 100)
      let cA0 := mulNegXUpper b.xaLo fca.lo + nhA0
      let cA1 := mulNegXUpper b.xaHi fca.lo + nhA1
      let cB0 := mulNegXUpper b.xbLo fcb.lo + nhB0
      let cB1 := mulNegXUpper b.xbHi fcb.lo + nhB1
      let worstInner := max cA0 cA1 + max cB0 cB1
      decide (baseHi + 14 * worstInner ≤ margin)
    | _, _, _, _, _, _, _, _, _ => false

def checkSlice105 (lo hi : Nat) : Bool :=
  ((boxes105.drop lo).take (hi - lo)).all checkOneBox105

-- ============================================================================
-- 3. EXACT SCALED-INTEGER BIVARIATE LAURENT POLYNOMIAL PROOF (0 < xA+xB <= 1/100)
-- ============================================================================
-- Pack monomial exponents (ix, id_) into a single Nat key = ix * 32 + (id_ + 4).
-- Since 0 <= ix <= 15 and -2 <= id_ <= 25, key is strictly injective and uses ONLY fast Nat equality!

abbrev IntPoly := List (Nat × Int)

def mkKey (ix : Nat) (idShifted : Nat) : Nat := ix * 32 + idShifted

def ipInsert (k : Nat) (v : Int) (p : IntPoly) : IntPoly :=
  if v == 0 then p
  else match p with
    | [] => [(k, v)]
    | (k', v') :: rest =>
      if k == k' then
        let s := v + v'
        if s == 0 then rest else (k, s) :: rest
      else (k', v') :: ipInsert k v rest

def ipAdd (a b : IntPoly) : IntPoly := b.foldl (fun acc (k, v) => ipInsert k v acc) a
def ipSub (a b : IntPoly) : IntPoly := b.foldl (fun acc (k, v) => ipInsert k (-v) acc) a
def ipScale (s : Int) (a : IntPoly) : IntPoly := a.map fun (k, v) => (k, s * v)
def ipShift (dk : Nat) (s : Int) (a : IntPoly) : IntPoly := a.map fun (k, v) => (k + dk, s * v)
def ipShiftDown (dk : Nat) (s : Int) (a : IntPoly) : IntPoly := a.map fun (k, v) => (k - dk, s * v)
def ipNoUnderflow5 (dk : Nat) (a : IntPoly) : Bool := a.all fun (k, _) => decide (k % 32 ≥ dk)
def ipNoOverflow5 (a : IntPoly) : Bool := a.all fun (k, _) => decide (k % 32 < 31)

def ipGet (p : IntPoly) (k : Nat) : Int :=
  match p.find? (fun (k', _) => k' == k) with
  | some (_, v) => v
  | none => 0

def pow100 (k : Nat) : Int :=
  match k with
  | 0 => 1
  | k' + 1 => 100 * pow100 k'

-- Key shift conventions: d^{+1} is +1, d^{-1} is -1, d^{-2} is -2, x^{+1} is +32, x*d is +33!
def apply2Tco (w : IntPoly × IntPoly × IntPoly × IntPoly) : IntPoly × IntPoly × IntPoly × IntPoly :=
  let (w0, w1, w2, w3) := w
  (ipAdd (ipScale 2 w0) (ipShiftDown 1 4 w2),
   ipAdd (ipShiftDown 2 8 w1) (ipShift 1 1 w3),
   ipShiftDown 2 8 w1,
   [])

def apply2Tch (isA : Bool) (w : IntPoly × IntPoly × IntPoly × IntPoly) : IntPoly × IntPoly × IntPoly × IntPoly :=
  let (w0, w1, w2, _w3) := w
  if isA then
    (ipAdd (ipScale 2 w0) (ipShift 33 1 w2),
     ipAdd (ipShift 1 1 w0) (ipShift 32 2 w1),
     ipShift 32 2 w1,
     ipScale 2 w0)
  else
    (ipAdd (ipScale 2 w0) (ipShift 1 1 w2),
     ipAdd (ipShift 1 1 w0) (ipScale 2 w1),
     ipScale 2 w1,
     ipScale 2 w0)

def mulLam2 (vi : IntPoly) : IntPoly :=
  -- (2 + 5x + d) * vi
  ipAdd (ipAdd (ipScale 2 vi) (ipShift 32 5 vi)) (ipShift 1 1 vi)

def verifySmallStripSeg (revA : List Bool) : Bool :=
  -- Base shift for id_ is +4, so (ix, id_) -> ix*32 + (id_ + 4).
  let v0 : IntPoly := [(mkKey 0 4, 50)]
  let v1 : IntPoly := [(mkKey 0 5, 30)]
  let v2 : IntPoly := [(mkKey 1 5, 30), (mkKey 0 6, 1)]
  let v3 : IntPoly := [(mkKey 0 4, 50)]
  let initOk := ipNoUnderflow5 2 v1 && ipNoUnderflow5 1 v2 && ipNoOverflow5 v3
  let (laneOk, w) := revA.foldl (fun (ok, acc) isA =>
    let nxt := apply2Tch isA acc
    (ok && ipNoOverflow5 nxt.1 && ipNoOverflow5 nxt.2.1 && ipNoOverflow5 nxt.2.2.1 && ipNoOverflow5 nxt.2.2.2, nxt)
  ) (initOk, apply2Tco (v0, v1, v2, v3))
  let sc : Int := Int.ofNat (2 ^ revA.length)
  let checkRow03 (wi vi : IntPoly) : Bool :=
    let degOk := wi.all fun (k, _) => decide (k / 32 + k % 32 ≥ 4)
    let diff := ipSub (ipScale sc (mulLam2 vi)) wi
    let c0 := ipGet diff (mkKey 0 4)
    let cx := ipGet diff (mkKey 1 4)
    let cd := ipGet diff (mkKey 0 5)
    let maxDeg := diff.foldl (fun mx (k, _) => max mx (k / 32 + k % 32 - 4)) 2
    let pMax := pow100 (maxDeg - 1)
    let (okD, rx, rd) := diff.foldl (fun (ok, ax, ad) (k, val) =>
      if k == mkKey 0 4 || k == mkKey 1 4 || k == mkKey 0 5 then (ok, ax, ad)
      else
        let ix := k / 32; let tot := ix + k % 32 - 4
        if tot < 2 then (false, ax, ad)
        else if val < 0 then
          let term := val * pow100 (maxDeg - tot)
          if ix ≥ 1 then (ok, ax + term, ad) else (ok, ax, ad + term)
        else (ok, ax, ad)
    ) (true, 0, 0)
    degOk && okD && decide (0 ≤ c0 ∧ 0 < cx * pMax + rx ∧ 0 < cd * pMax + rd)
  let checkRow1 (wi vi : IntPoly) : Bool :=
    let degOk := wi.all fun (k, _) => decide (k / 32 + k % 32 ≥ 4)
    let diff := ipSub (ipScale sc (mulLam2 vi)) wi
    let cd := ipGet diff (mkKey 0 5)
    let maxDeg := diff.foldl (fun mx (k, _) => max mx (k / 32 + k % 32 - 4)) 2
    let pMax := pow100 (maxDeg - 1)
    let (okD, rem) := diff.foldl (fun (ok, a) (k, val) =>
      if k == mkKey 0 5 then (ok, a)
      else
        let tot := k / 32 + k % 32 - 4
        if tot < 2 then (false, a)
        else if val < 0 then (ok, a + val * pow100 (maxDeg - tot))
        else (ok, a)
    ) (true, 0)
    degOk && okD && decide (0 < cd * pMax + rem)
  let checkRow2 (wi vi : IntPoly) : Bool :=
    let degOk := wi.all fun (k, _) => decide (k / 32 + k % 32 ≥ 4)
    let diff := ipSub (ipScale sc (mulLam2 vi)) wi
    let cxd := ipGet diff (mkKey 1 5)
    let cdd := ipGet diff (mkKey 0 6)
    let maxDeg := diff.foldl (fun mx (k, _) => max mx (k / 32 + k % 32 - 4)) 3
    let pMax := pow100 (maxDeg - 2)
    let (okD, rxd, rdd) := diff.foldl (fun (ok, ax, ad) (k, val) =>
      if k == mkKey 1 5 || k == mkKey 0 6 then (ok, ax, ad)
      else
        let ix := k / 32; let tot := ix + k % 32 - 4
        if tot < 3 then (false, ax, ad)
        else if val < 0 then
          let term := val * pow100 (maxDeg - tot)
          if ix ≥ 1 then (ok, ax + term, ad) else (ok, ax, ad + term)
        else (ok, ax, ad)
    ) (true, 0, 0)
    degOk && okD && decide (0 < cxd * pMax + rxd ∧ 0 < cdd * pMax + rdd)
  laneOk && checkRow03 w.1 v0 && checkRow1 w.2.1 v1 && checkRow2 w.2.2.1 v2 && checkRow03 w.2.2.2 v3

def verifySmallStrip105 : Bool :=
  verifySmallStripSeg seg10RevA && verifySmallStripSeg seg9RevA &&
  decide (1050 - 14 * 99 = -336)

-- ============================================================================
-- 4. EXHAUSTIVE 936-TOUR NAGDA APP D.2 GADGET (FLAT STRUCTURAL RECURSION — FAST!)
-- ============================================================================

def isConn8Bool (e45 e56 e67 e74 e03 e13 e23 : Bool) : Bool :=
  let step (v0 v1 v2 v3 v4 v5 v6 v7 : Bool) :=
    (v0 || v4 || (e03 && v3),
     v1 || v5 || (e13 && v3),
     v2 || v6 || v7 || (e23 && v3),
     v3 || (e03 && v0) || (e13 && v1) || (e23 && v2),
     v4 || v0 || (e45 && v5) || (e74 && v7),
     v5 || v1 || (e45 && v4) || (e56 && v6),
     v6 || v2 || (e56 && v5) || (e67 && v7),
     v7 || v2 || (e67 && v6) || (e74 && v4))
  let s1 := step true false false false false false false false
  let s2 := step s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2.1 s1.2.2.2.2.2.2.1 s1.2.2.2.2.2.2.2
  let s3 := step s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2.1 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.2
  let s4 := step s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1 s3.2.2.2.2.1 s3.2.2.2.2.2.1 s3.2.2.2.2.2.2.1 s3.2.2.2.2.2.2.2
  let s5 := step s4.1 s4.2.1 s4.2.2.1 s4.2.2.2.1 s4.2.2.2.2.1 s4.2.2.2.2.2.1 s4.2.2.2.2.2.2.1 s4.2.2.2.2.2.2.2
  let s6 := step s5.1 s5.2.1 s5.2.2.1 s5.2.2.2.1 s5.2.2.2.2.1 s5.2.2.2.2.2.1 s5.2.2.2.2.2.2.1 s5.2.2.2.2.2.2.2
  let s7 := step s6.1 s6.2.1 s6.2.2.1 s6.2.2.2.1 s6.2.2.2.2.1 s6.2.2.2.2.2.1 s6.2.2.2.2.2.2.1 s6.2.2.2.2.2.2.2
  s7.1 && s7.2.1 && s7.2.2.1 && s7.2.2.2.1 && s7.2.2.2.2.1 && s7.2.2.2.2.2.1 && s7.2.2.2.2.2.2.1 && s7.2.2.2.2.2.2.2

/-- Evaluate one of the 324 aux-even fragments (idx in 0..323):
      idx = uIdx * 4 + f0Bit * 2 + f2Bit, where uIdx in 0..80 encodes (u0,u1,u2,u3) in {0,1,2}^4. -/
def evalNagdaFrag (idx : Nat) (acc : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let uIdx := idx / 4
  let f0 := (idx / 2) % 2 + 1
  let f2 := idx % 2 + 1
  let u0 := uIdx / 27
  let u1 := (uIdx / 9) % 3
  let u2 := (uIdx / 3) % 3
  let u3 := uIdx % 3
  let f4 := if (u1 + u2) % 2 == 1 then 1 else 2
  let f5 := if (u2 + u3) % 2 == 1 then 1 else 2
  let f1 := if (f0 + u0 + u3) % 2 == 1 then 1 else 2
  let f3 := if (f2 + u0 + u1) % 2 == 1 then 1 else 2
  let e45 := decide (u0 > 0); let e56 := decide (u1 > 0)
  let e67 := decide (u2 > 0); let e74 := decide (u3 > 0)
  let d0 := f0 + f1; let d1 := f2 + f3; let d2 := f4 + f5
  let wt2 := 2 * (f0 + f1 + f2 + f3 + f4 + f5 + u0 + u1 + u2 + u3)
  let allF1 := f0 == 1 && f1 == 1 && f2 == 1 && f3 == 1 && f4 == 1 && f5 == 1
  let chk (m0 m1 m2 : Nat) (a : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
    let (cA, s18, s6, s2, s26, ms, o18, o6, o2, o26) := a
    if (m0 + m1 + m2) % 2 != 0 then a
    else if isConn8Bool e45 e56 e67 e74 (decide (m0 > 0)) (decide (m1 > 0)) (decide (m2 > 0)) then
      let tot2 := wt2 + m0 + m1 + m2
      let k1 := (if m0 == 1 then 1 else 0) + (if m1 == 1 then 1 else 0) + (if m2 == 1 then 1 else 0)
      let k2 := (if m0 == 2 then 1 else 0) + (if m1 == 2 then 1 else 0) + (if m2 == 2 then 1 else 0)
      let pen2 := if k1 == 0 && k2 % 2 == 0 then 2 else 0
      let val2 := tot2 - k1 - pen2
      (cA + 1,
       if m0 == 2 && m1 == 0 && m2 == 0 then min s18 tot2 else s18,
       if m0 == 0 && m1 == 2 && m2 == 0 then min s6 tot2 else s6,
       if m0 == 0 && m1 == 0 && m2 == 2 then min s2 tot2 else s2,
       if m0 == 2 && m1 == 2 && m2 == 2 then min s26 tot2 else s26,
       min ms val2,
       if allF1 && m0 == 2 && m1 == 0 && m2 == 0 then min o18 tot2 else o18,
       if allF1 && m0 == 0 && m1 == 2 && m2 == 0 then min o6 tot2 else o6,
       if allF1 && m0 == 0 && m1 == 0 && m2 == 2 then min o2 tot2 else o2,
       if allF1 && m0 == 2 && m1 == 2 && m2 == 2 then min o26 tot2 else o26)
    else a
  let o0 := if d0 % 2 != 0 then [1] else [0, 2]
  let o1 := if d1 % 2 != 0 then [1] else [0, 2]
  let o2 := if d2 % 2 != 0 then [1] else [0, 2]
  o0.foldl (fun a0 m0 => o1.foldl (fun a1 m1 => o2.foldl (fun a2 m2 => chk m0 m1 m2 a2) a1) a0) acc

/-- Balanced binary-tree map-reduce over [lo, lo + len): max WHNF stack depth <= depth (<= 11)! -/
def mapReduceRange {α : Type} (empty : α) (combine : α → α → α) (f : Nat → α) :
    Nat → Nat → Nat → α
  | _, _, 0 => empty
  | _, lo, 1 => f lo
  | 0, _, _ => empty
  | depth + 1, lo, len =>
    let half := len / 2
    combine (mapReduceRange empty combine f depth lo half)
            (mapReduceRange empty combine f depth (lo + half) (len - half))

def mergeNagda (a b : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) := a
  let (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9) := b
  (a0 + b0, min a1 b1, min a2 b2, min a3 b3, min a4 b4, min a5 b5,
   min a6 b6, min a7 b7, min a8 b8, min a9 b9)

def verifyNagdaGadget936 : Bool :=
  let init := (0, 999, 999, 999, 999, 999, 999, 999, 999, 999)
  let (cnt, b18, b6, b2, b26, minS2, f18, f6, f2, f26) :=
    mapReduceRange init mergeNagda (fun idx => evalNagdaFrag idx init) 10 0 324
  cnt == 936 && max (max b18 b6) (max b2 b26) == 20 && minS2 == 20 &&
  f18 == 20 && f6 == 20 && f2 == 20 && f26 == 20

def verifyGraphic3Path : Bool :=
  let (ok, adm) := ([0, 1, 2] : List Nat).foldl (fun acc m1 =>
    ([0, 1, 2] : List Nat).foldl (fun acc2 m2 =>
      ([0, 1, 2] : List Nat).foldl (fun (okAcc, admAcc) m3 =>
        let da := m1 + m2; let db := m2 + m3
        if da == 0 || da % 2 != 0 || db == 0 || db % 2 != 0 || (m1 == 0 && m3 == 0) then (okAcc, admAcc)
        else
          let cost := m1 + m2 + m3
          let good := if m1 % 2 == 1 then (m3 % 2 == 1 && cost ≥ 3) else (m3 % 2 == 0 && cost ≥ 4)
          (okAcc && good, admAcc + 1)
      ) acc2
    ) acc
  ) (true, 0)
  ok && adm == 5

-- ============================================================================
-- 5. ATSP 66/65 PURE KERNEL VERIFICATION (10 INTERVALS + STRIP + KLS GADGETS)
-- ============================================================================

def upperLnLamAtsp (e c u : Q) (v : Q × Q × Q × Q) : Option Int :=
  let en := e.num.natAbs; let ed := e.den
  let cn := c.num.natAbs; let cd := c.den
  let un := u.num.natAbs; let ud := u.den
  let ecn := en * cn; let ecd := ed * cd
  let eun := en * un; let eud := ed * ud
  let (v0, v1, v2, v3) := v
  let wInit := (
    mulDivCeil v0.num.natAbs W_SCALE v0.den,
    mulDivCeil v1.num.natAbs W_SCALE v1.den,
    mulDivCeil v2.num.natAbs W_SCALE v2.den,
    mulDivCeil v3.num.natAbs W_SCALE v3.den
  )
  let w0 := stepCoN wInit en ed cn cd ecn ecd
  let w5 := ([0, 1, 2, 3, 4] : List Nat).foldl (fun acc _ =>
    stepChN acc en ed un ud eun eud
  ) w0
  let (mn01, md01) := maxRatio2 (w5.1 * v0.den) (W_SCALE * v0.num.natAbs) (w5.2.1 * v1.den) (W_SCALE * v1.num.natAbs)
  let (mn23, md23) := maxRatio2 (w5.2.2.1 * v2.den) (W_SCALE * v2.num.natAbs) (w5.2.2.2 * v3.den) (W_SCALE * v3.num.natAbs)
  let (mn, md) := maxRatio2 mn01 md01 mn23 md23
  match lnRatioChecked mn md with
  | some fi => some fi.hi
  | none => none

def checkOneIv66 (it : IvCert66) : Bool :=
  let ec := it.e.mul it.c
  let ok := it.e.isPos && it.e.ltBool (Q.ofNat 1) && it.c.isPos && ec.leBool (Q.ofNat 1) &&
            it.u.isPos && it.v.1.isPos && it.v.2.1.isPos && it.v.2.2.1.isPos && it.v.2.2.2.isPos
  if !ok then false
  else
    match upperLnLamAtsp it.e it.c it.u it.v,
          lnQChecked ec,
          lnQChecked it.u,
          negHUpperChecked it.xLo,
          negHUpperChecked it.xHi with
    | some llam, some fec, some fu, some nhLo, some nhHi =>
      let baseHi := 2 * llam - fec.lo
      let margin := Int.neg (SCALE_I / 100)
      let innerLo := mulNegXUpper (it.xLo.add it.xLo) fu.lo + nhLo
      let innerHi := mulNegXUpper (it.xHi.add it.xHi) fu.lo + nhHi
      decide (baseHi + 5 * innerLo ≤ margin ∧ baseHi + 5 * innerHi ≤ margin)
    | _, _, _, _, _ => false

def checkAtspCover66 : Bool :=
  match intervals66 with
  | [] => false
  | h :: _ =>
    let startOk := h.xLo.leBool delta0Q
    let (chainOk, curHi) := intervals66.foldl (fun (ok, cur) it =>
      (ok && it.xLo.ltBool it.xHi && it.xLo.leBool cur, if cur.ltBool it.xHi then it.xHi else cur)
    ) (startOk, h.xLo)
    chainOk && (Q.pos 9 9).leBool curHi

def pow10 (k : Nat) : Int :=
  match k with
  | 0 => 1
  | k' + 1 => 10 * pow10 k'

def verifySmallStripAtsp66 : Bool :=
  -- Univariate Laurent polynomial proof in y = sqrt(x) on 0 < y <= 1/10 (x = y^2 <= 1/100) for ATSP tau=5:
  --   E = y^2, C = y^{-2} (E*C = 1), U = y (so U^2 = x -> -2*x*ln(U) + x*ln(x) = 0 identically!).
  -- Key is y-degree shifted by +2 (so deg d in [-2, 14] -> k = d + 2 in [0, 16]).
  let applyTco (w : IntPoly × IntPoly × IntPoly × IntPoly) : IntPoly × IntPoly × IntPoly × IntPoly :=
    let (w0, w1, w2, w3) := w
    (ipAdd w0 w2, ipAdd (ipShiftDown 2 1 w1) (ipShift 2 1 w3), ipShiftDown 2 1 w1, [])
  let applyTch (w : IntPoly × IntPoly × IntPoly × IntPoly) : IntPoly × IntPoly × IntPoly × IntPoly :=
    let (w0, w1, w2, _w3) := w
    (ipAdd w0 (ipShift 3 1 w2), ipAdd (ipShift 2 1 w0) (ipShift 1 1 w1), ipShift 1 1 w1, w0)
  let v0 : IntPoly := [(2, 1)]
  let v1 : IntPoly := [(4, 2)]
  let v2 : IntPoly := [(5, 2)]
  let v3 : IntPoly := [(2, 1)]
  let noUnderflow := v1.all fun (k, _) => decide (k ≥ 2)
  let w0 := applyTco (v0, v1, v2, v3)
  let w5 := ([0, 1, 2, 3, 4] : List Nat).foldl (fun acc _ => applyTch acc) w0
  let chkRow (wi vi : IntPoly) : Bool :=
    let rhs := ipAdd vi (ipShift 2 1 vi) -- (1 + y^2) * vi = (1 + x) * vi
    let diff := ipSub rhs wi
    match diff with
    | [] => false
    | (k0, _) :: _ =>
      let leadK := diff.foldl (fun mn (k, _) => min mn k) k0
      let maxK := diff.foldl (fun mx (k, _) => max mx k) k0
      if leadK < 2 then false
      else
        let leadC := ipGet diff leadK
        let pMax := pow10 (maxK - leadK)
        let rem := diff.foldl (fun acc (k, val) =>
          if k == leadK then acc
          else if val < 0 then acc + val * pow10 (maxK - k)
          else acc
        ) 0
        decide (57 * pMax < 100 * (leadC * pMax + rem))
  noUnderflow && chkRow w5.1 v0 && chkRow w5.2.1 v1 && chkRow w5.2.2.1 v2 && chkRow w5.2.2.2 v3 &&
  decide (200 - 5 * 99 = -295) -- Phi(x) <= 2*ln(1+x) + 5*(1-x)*ln(1-x) <= (2 - 5*99/100)*x = (-59/20)*x < 0

def evalKlsContactSingle (idx : Nat) : Bool × Nat :=
  let a := idx / 243
  let b := (idx / 81) % 3
  let p := (idx / 27) % 3
  let q := (idx / 9) % 3
  let f1 := (idx / 3) % 3
  let f0 := idx % 3
  if a + b + p + q == 0 || f1 + f0 == 0 then (true, 0)
  else if a + f0 != q + f1 || p + f1 != b + f0 then (true, 0)
  else
    let ex : Int := Int.ofNat (q + f1 + b + f0) - 2
    let h1 := a == 1 && b == 1 && p == 0 && q == 0 && f1 == 1 && f0 == 0
    let h0 := a == 0 && b == 0 && p == 1 && q == 1 && f1 == 0 && f0 == 1
    if ex == 0 then (h1 || h0, 0)
    else
      let b1 (cond : Bool) : Int := if cond then 1 else 0
      let v0 := b1 (a > 0) + b1 (b > 0)
      let v1 := b1 (a == 0) + b1 (b == 0)
      let ok := decide (ex ≥ 0 ∧ ((v0 ≤ ex ∧ v1 ≤ ex) ∨ (min v0 v1 + 1 ≤ ex)))
      (ok, 1)

def verifyKlsContactAtsp66 : Bool :=
  let (ok, cnt) := mapReduceRange (true, 0) (fun x y => (x.1 && y.1, x.2 + y.2)) evalKlsContactSingle 11 0 729
  ok && cnt == 32

def evalKlsCheckerSingle (idx : Nat) : Bool × Nat :=
  let a := idx / 243
  let b := (idx / 81) % 3
  let c := (idx / 27) % 3
  let d := (idx / 9) % 3
  let fun_ := (idx / 3) % 3
  let fnu := idx % 3
  if a + b + c + d == 0 || fun_ + fnu == 0 then (true, 0)
  else if a + fnu != d + fun_ || c + fun_ != b + fnu then (true, 0)
  else
    let cr : Int := Int.ofNat (2 * (fun_ + fnu) + b + d) - 3
    let uHon := a == b && a ≤ 1
    let nHon := c == d && c ≤ 1
    let b1 (p : Bool) : Int := if p then 1 else 0
    let req : Int :=
      if uHon && nHon then if a != c then 0 else 3
      else if uHon then
        if a == 1 then b1 (c > 0) + b1 (d > 0) else b1 (c == 0) + b1 (d == 0)
      else if nHon then
        if c == 1 then b1 (a > 0) + b1 (b > 0) else b1 (a == 0) + b1 (b == 0)
      else
        let v10 := b1 (a == 0) + b1 (b == 0) + b1 (c > 0) + b1 (d > 0)
        let v01 := b1 (a > 0) + b1 (b > 0) + b1 (c == 0) + b1 (d == 0)
        min v10 v01
    (decide (cr ≥ 0 ∧ cr ≥ req), 1)

def verifyKlsCheckerAtsp66 : Bool :=
  let (ok, cnt) := mapReduceRange (true, 0) (fun x y => (x.1 && y.1, x.2 + y.2)) evalKlsCheckerSingle 11 0 729
  ok && cnt == 34

/-- Exhaustive 8-case honest out-degree-1 verification of KLS G^{3A}_j (arXiv:1303.6437v2 Sec 6.2).
    Nodes: 0=sj, 1=e1, 2=e2, 3=e3, 4=tj, 5=xl, 6=yl, 7=zl. -/
def stepG3aNxt (x y z sjTo e1To e2To e3To cur : Nat) : Nat :=
  if cur == 0 then sjTo
  else if cur == 1 then e1To
  else if cur == 2 then e2To
  else if cur == 3 then e3To
  else if cur == 5 && x == 0 then 2
  else if cur == 6 && y == 0 then 3
  else if cur == 7 && z == 0 then 1
  else 99

def walkG3a (x y z sjTo e1To e2To e3To : Nat) : Nat → Nat → Bool → Bool → Bool → Bool
  | 0, _, _, _, _ => false
  | f + 1, cur, s1, s2, s3 =>
    if cur == 4 then s1 && s2 && s3
    else if cur == 99 then false
    else
      let nxt := stepG3aNxt x y z sjTo e1To e2To e3To cur
      walkG3a x y z sjTo e1To e2To e3To f nxt (s1 || cur == 1) (s2 || cur == 2) (s3 || cur == 3)

def verifyKlsG3aHonestAtsp66 : Bool :=
  let checkCase (x y z : Nat) : Bool :=
    let e1Opts := if x == 0 then [5] else [3, 4]
    let e2Opts := if y == 0 then [6] else [1, 4]
    let e3Opts := if z == 0 then [7] else [2, 4]
    let cnt := ([1, 2, 3] : List Nat).foldl (fun a0 sjTo =>
      e1Opts.foldl (fun a1 e1To =>
        e2Opts.foldl (fun a2 e2To =>
          e3Opts.foldl (fun a3 e3To =>
            let targets := [sjTo, e1To, e2To, e3To] ++
              (if x == 0 then [2] else []) ++ (if y == 0 then [3] else []) ++ (if z == 0 then [1] else [])
            let c1 := (targets.filter (fun v => v == 1)).length
            let c2 := (targets.filter (fun v => v == 2)).length
            let c3 := (targets.filter (fun v => v == 3)).length
            let c4 := (targets.filter (fun v => v == 4)).length
            if c1 == 1 && c2 == 1 && c3 == 1 && c4 == 1 &&
               walkG3a x y z sjTo e1To e2To e3To 9 0 false false false then
              a3 + 1
            else a3
          ) a2
        ) a1
      ) a0
    ) 0
    if (x + y + z) % 2 == 1 then cnt ≥ 1 else cnt == 0
  ([0, 1] : List Nat).all fun x =>
    ([0, 1] : List Nat).all fun y =>
      ([0, 1] : List Nat).all fun z => checkCase x y z

def checkAtspAll66 : Bool :=
  intervals66.length == 10 && checkAtspCover66 && intervals66.all checkOneIv66 &&
  verifySmallStripAtsp66 && verifyKlsCheckerAtsp66 && verifyKlsContactAtsp66 && verifyKlsG3aHonestAtsp66

-- ============================================================================
-- 6. PURE KERNEL THEOREMS (ZERO native_decide! 12 SMALL CHUNKS OF 6 BOXES!)
-- ============================================================================

theorem thm_quadtree_105 : checkQuadtree105 = true := by decide

set_option maxHeartbeats 1200000 in
theorem thm_strip_105 : verifySmallStrip105 = true := by decide

set_option maxHeartbeats 1200000 in
theorem thm_gadget_936 : verifyNagdaGadget936 = true := by decide

theorem thm_graphic_3path : verifyGraphic3Path = true := by decide

set_option maxHeartbeats 800000 in
theorem thm_atsp_66_65 : checkAtspAll66 = true := by decide

theorem thm_b00 : checkSlice105 0 6 = true := by decide
theorem thm_b01 : checkSlice105 6 12 = true := by decide
theorem thm_b02 : checkSlice105 12 18 = true := by decide
theorem thm_b03 : checkSlice105 18 24 = true := by decide
theorem thm_b04 : checkSlice105 24 30 = true := by decide
theorem thm_b05 : checkSlice105 30 36 = true := by decide
theorem thm_b06 : checkSlice105 36 42 = true := by decide
theorem thm_b07 : checkSlice105 42 48 = true := by decide
theorem thm_b08 : checkSlice105 48 54 = true := by decide
theorem thm_b09 : checkSlice105 54 60 = true := by decide
theorem thm_b10 : checkSlice105 60 66 = true := by decide
theorem thm_b11 : checkSlice105 66 72 = true := by decide

def checkAllBoxes105 : Bool :=
  boxes105.length == 72 &&
  checkSlice105 0 6 && checkSlice105 6 12 && checkSlice105 12 18 && checkSlice105 18 24 &&
  checkSlice105 24 30 && checkSlice105 30 36 && checkSlice105 36 42 && checkSlice105 42 48 &&
  checkSlice105 48 54 && checkSlice105 54 60 && checkSlice105 60 66 && checkSlice105 66 72

theorem thm_bulk_105 : checkAllBoxes105 = true := by
  unfold checkAllBoxes105
  have hlen : (boxes105.length == 72) = true := by decide
  rw [hlen, thm_b00, thm_b01, thm_b02, thm_b03, thm_b04, thm_b05,
      thm_b06, thm_b07, thm_b08, thm_b09, thm_b10, thm_b11]
  rfl

theorem thm_ratios_exact :
    (105 * 106 > 104 * 107) ∧
    (105 * 110 > 104 * 111) ∧
    (241 * 734 > 240 * 737) ∧
    (241 * 2634 > 240 * 2639) ∧
    (241 * 534 > 240 * 535) ∧
    (66 * 74 > 65 * 75) := by decide

end TspPhase3
