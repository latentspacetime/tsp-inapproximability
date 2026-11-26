/-
  MathForgeTsp/PathTspCorollary.lean
  Complete Lean 4 + Mathlib kernel proof of the 3-line specified-endpoint
  Metric Path TSP vertex-duplication bijection (`|V| >= 2`, `0 < eta <= 2 * min_{u != v} d(v, u)`).

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace MathForgeTsp

section MetricExtension

variable {V : Type*} [DecidableEq V]

/-- Duplicated metric on `Option V` (`none` = duplicated terminal `t`, `some u` = original vertex `u`):
    `dupDist (some v) none = η`, `dupDist (some u) none = d u v` for `u ≠ v`. -/
def dupDist (d : V → V → ℝ) (v : V) (η : ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | some u, some w => d u w
  | some u, none => if u = v then η else d u v
  | none, some u => if u = v then η else d v u

theorem dupDist_self [MetricSpace V] (v : V) (η : ℝ) (x : Option V) :
    dupDist dist v η x x = 0 := by
  cases x with
  | none => rfl
  | some u => exact dist_self u

theorem dupDist_comm [MetricSpace V] (v : V) (η : ℝ) (x y : Option V) :
    dupDist dist v η x y = dupDist dist v η y x := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some u =>
      simp only [dupDist]
      split_ifs <;> simp [dist_comm]
  | some u =>
    cases y with
    | none =>
      simp only [dupDist]
      split_ifs <;> simp [dist_comm]
    | some w => exact dist_comm u w

theorem dupDist_nonneg [MetricSpace V] (v : V) (η : ℝ) (hη : 0 < η) (x y : Option V) :
    0 ≤ dupDist dist v η x y := by
  cases x with
  | none =>
    cases y with
    | none => exact le_rfl
    | some u =>
      simp only [dupDist]
      split_ifs
      · exact le_of_lt hη
      · exact dist_nonneg
  | some u =>
    cases y with
    | none =>
      simp only [dupDist]
      split_ifs
      · exact le_of_lt hη
      · exact dist_nonneg
    | some w => exact dist_nonneg

theorem dupDist_eq_zero [MetricSpace V] (v : V) (η : ℝ) (hη : 0 < η) (x y : Option V) :
    dupDist dist v η x y = 0 ↔ x = y := by
  constructor
  · intro h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some u =>
        simp only [dupDist] at h
        split_ifs at h with huv
        · linarith
        · exact absurd (dist_eq_zero.mp h).symm huv
    | some u =>
      cases y with
      | none =>
        simp only [dupDist] at h
        split_ifs at h with huv
        · linarith
        · exact absurd (dist_eq_zero.mp h) huv
      | some w =>
        exact congrArg some (dist_eq_zero.mp h)
  · rintro rfl
    exact dupDist_self v η x

theorem dupDist_triangle [MetricSpace V] (v : V) (η : ℝ)
    (hη_pos : 0 < η) (hη_ub : ∀ u : V, u ≠ v → η ≤ 2 * dist v u)
    (x y z : Option V) :
    dupDist dist v η x z ≤ dupDist dist v η x y + dupDist dist v η y z := by
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [dupDist_self, zero_add, le_refl]
    | some w =>
      cases z with
      | none =>
        simp only [dupDist_self]
        linarith [dupDist_nonneg v η hη_pos none (some w), dupDist_nonneg v η hη_pos (some w) none]
      | some t =>
        simp only [dupDist]
        split_ifs with htv hwv hwv
        · linarith [dist_nonneg (x := w) (y := t)]
        · have h2 := hη_ub w hwv
          rw [htv, dist_comm w v]
          linarith
        · rw [hwv]; linarith
        · exact dist_triangle v w t
  | some u =>
    cases y with
    | none =>
      cases z with
      | none =>
        simp only [dupDist_self, add_zero, le_refl]
      | some t =>
        simp only [dupDist]
        split_ifs with huv htv htv
        · rw [huv, htv, dist_self]; linarith
        · rw [huv]; linarith
        · rw [htv]; linarith
        · exact dist_triangle u v t
    | some w =>
      cases z with
      | none =>
        simp only [dupDist]
        split_ifs with huv hwv hwv
        · linarith [dist_nonneg (x := u) (y := w)]
        · have h2 := hη_ub w hwv
          rw [huv, dist_comm w v]
          linarith
        · rw [hwv]; linarith
        · exact dist_triangle u w v
      | some t =>
        exact dist_triangle u w t

/-- The duplicated vertex space `(Option V, dupDist)` is a valid `MetricSpace`. -/
noncomputable def dupMetricSpace [MetricSpace V] (v : V) (η : ℝ)
    (hη_pos : 0 < η) (hη_ub : ∀ u : V, u ≠ v → η ≤ 2 * dist v u) : MetricSpace (Option V) where
  dist := dupDist dist v η
  dist_self := dupDist_self v η
  dist_comm := dupDist_comm v η
  dist_triangle := dupDist_triangle v η hη_pos hη_ub
  eq_of_dist_eq_zero := fun {x y} h => (dupDist_eq_zero v η hη_pos x y).mp h

end MetricExtension

-- ============================================================================
-- WEIGHT-PRESERVING BIJECTION: HAMILTONIAN CYCLES ON V <-> (some v, none)-PATHS
-- ============================================================================

section Bijection

variable {V : Type*} [Fintype V]

/-- Cost of walking along a list of vertices under edge weight `w`. -/
def pathCost {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => w a b + pathCost w (b :: rest)

/-- Cost of a Hamiltonian cycle given as a list starting at `v` (closed by returning to `v`). -/
def cycleCost (d : V → V → ℝ) (v : V) (L : List V) : ℝ :=
  pathCost d (L ++ [v])

/-- A Hamiltonian cycle on `V` rooted at `v`: a duplicate-free listing of all vertices starting with `v`. -/
structure HamCycle (V : Type*) [Fintype V] (v : V) where
  verts : List V
  nodup : verts.Nodup
  mem_all : ∀ u : V, u ∈ verts
  head_eq : verts.head? = some v

/-- A Hamiltonian path on `Option V` from `some v` to `none`: a duplicate-free listing of all
    vertices of `Option V` starting at `some v` and ending at `none`. -/
structure HamPath (V : Type*) [Fintype V] (v : V) where
  verts : List (Option V)
  nodup : verts.Nodup
  mem_all : ∀ x : Option V, x ∈ verts
  head_eq : verts.head? = some (some v)
  last_eq : verts.getLast? = some none

private lemma hamCycle_length [DecidableEq V] (v : V) (c : HamCycle V v) :
    c.verts.length = Fintype.card V := by
  have h1 : c.verts.toFinset = Finset.univ := by
    ext u
    simp [c.mem_all u]
  rw [← List.toFinset_card_of_nodup c.nodup, h1, Finset.card_univ]

private lemma hamPath_length [DecidableEq V] (v : V) (p : HamPath V v) :
    p.verts.length = Fintype.card V + 1 := by
  have h1 : p.verts.toFinset = Finset.univ := by
    ext x
    simp [p.mem_all x]
  rw [← List.toFinset_card_of_nodup p.nodup, h1, Finset.card_univ, Fintype.card_option]

private lemma list_eq_dropLast_concat {α : Type*} {L : List α} {a : α} (h : L.getLast? = some a) :
    L = L.dropLast ++ [a] := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := List.cons_ne_nil x xs
    have hlast : (x :: xs).getLast hne = a := by
      rw [List.getLast?_eq_getLast (x :: xs) hne] at h
      exact Option.some.inj h
    simpa [hlast] using (List.dropLast_append_getLast hne).symm

private lemma map_some_filterMap_id {α : Type*} {L : List (Option α)} (hnone : none ∉ L) :
    (L.filterMap id).map some = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact absurd (List.Mem.head xs) hnone
    | some u =>
      simp only [List.filterMap_cons, id_eq, List.map_cons]
      congr 1
      exact ih (fun h => hnone (List.Mem.tail _ h))

/-- Forward map: append `none` after mapping every original vertex through `some`. -/
def hamCycleToPath (v : V) (c : HamCycle V v) : HamPath V v where
  verts := c.verts.map some ++ [none]
  nodup := by
    rw [List.nodup_append]
    refine ⟨c.nodup.map (Option.some_injective V), List.nodup_singleton none, ?_⟩
    intro x hx hy
    simp only [List.mem_map, List.mem_singleton] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    exact Option.some_ne_none u hy
  mem_all := by
    intro x
    cases x with
    | none => simp
    | some u => simp [c.mem_all u]
  head_eq := by
    cases h : c.verts with
    | nil =>
      have := c.head_eq
      rw [h] at this
      simp at this
    | cons u us =>
      have hv : u = v := by
        have := c.head_eq
        rw [h] at this
        simpa using this
      simp [hv]
  last_eq := by
    simp

/-- Inverse map: drop the terminal `none` and unwrap `some`. -/
def hamPathToCycle [DecidableEq V] (v : V) (hcard : 2 ≤ Fintype.card V) (p : HamPath V v) :
    HamCycle V v :=
  let body := p.verts.dropLast
  have hsplit : p.verts = body ++ [none] := list_eq_dropLast_concat p.last_eq
  have hnone : none ∉ body := by
    intro hmem
    have hnd := p.nodup
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 hmem (List.Mem.head [])
  have hmap : (body.filterMap id).map some = body := map_some_filterMap_id hnone
  { verts := body.filterMap id
    nodup := by
      have hnd_body : body.Nodup := by
        have hnd := p.nodup
        rw [hsplit, List.nodup_append] at hnd
        exact hnd.1
      rw [← hmap] at hnd_body
      exact List.Nodup.of_map some hnd_body
    mem_all := by
      intro u
      have hmem : some u ∈ p.verts := p.mem_all (some u)
      rw [hsplit, List.mem_append, List.mem_singleton] at hmem
      have hbody : some u ∈ body := hmem.resolve_right (Option.some_ne_none u)
      rw [← hmap, List.mem_map] at hbody
      rcases hbody with ⟨w, hw, hw_eq⟩
      exact (Option.some.inj hw_eq) ▸ hw
    head_eq := by
      have hlen : body.length = Fintype.card V := by
        have hp := hamPath_length v p
        rw [hsplit, List.length_append, List.length_singleton] at hp
        omega
      have hne : body ≠ [] := by
        intro hemp
        rw [hemp] at hlen
        simp at hlen
        omega
      cases hb : body with
      | nil => exact absurd hb hne
      | cons x xs =>
        have hx : x = some v := by
          have hh := p.head_eq
          rw [hsplit, hb] at hh
          simpa using hh
        subst hx
        simp }

/-- Explicit bijection between Hamiltonian cycles on `V` rooted at `v` and
    Hamiltonian `(some v)`-to-`none` paths on `Option V` whenever `|V| ≥ 2`. -/
def hamCycleEquivHamPath [DecidableEq V] (v : V) (hcard : 2 ≤ Fintype.card V) :
    HamCycle V v ≃ HamPath V v where
  toFun := hamCycleToPath v
  invFun := hamPathToCycle v hcard
  left_inv := by
    intro c
    cases c with | mk verts nodup mem_all head_eq =>
    simp only [hamPathToCycle, hamCycleToPath]
    congr 1
    have hdrop : (verts.map some ++ [none]).dropLast = verts.map some := by
      rw [List.dropLast_concat]
    rw [hdrop]
    clear nodup mem_all head_eq hdrop
    induction verts with
    | nil => rfl
    | cons u us ih => simp [ih]
  right_inv := by
    intro p
    cases p with | mk verts nodup mem_all head_eq last_eq =>
    simp only [hamPathToCycle, hamCycleToPath]
    congr 1
    have hsplit : verts = verts.dropLast ++ [none] := list_eq_dropLast_concat last_eq
    have hnone : none ∉ verts.dropLast := by
      intro hmem
      rw [hsplit, List.nodup_append] at nodup
      exact nodup.2.2 hmem (List.Mem.head [])
    rw [map_some_filterMap_id hnone]
    exact hsplit.symm

omit [Fintype V] in
private lemma pathCost_map_some_append_none [DecidableEq V] (d : V → V → ℝ) (v : V) (η : ℝ)
    (L : List V) (hlast : ∀ u, L.getLast? = some u → u ≠ v) :
    pathCost (dupDist d v η) (L.map some ++ [none]) = pathCost d (L ++ [v]) := by
  induction L with
  | nil => simp [pathCost]
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hav : a ≠ v := hlast a rfl
      simp [pathCost, dupDist, hav]
    | cons b bs =>
      have hlast' : ∀ u, (b :: bs).getLast? = some u → u ≠ v := by
        intro u hu
        apply hlast u
        simpa [List.getLast?_cons_cons] using hu
      have hrec := ih hlast'
      simp only [List.map_cons, List.cons_append, pathCost, dupDist]
      exact congrArg (d a b + ·) hrec

/-- No Hamiltonian `(some v)`-to-`none` path traverses the edge `(some v, none)` when `|V| ≥ 2`. -/
theorem hamPath_not_traverse_vt [DecidableEq V] (v : V) (hcard : 2 ≤ Fintype.card V)
    (p : HamPath V v) :
    ∀ i (hi : i + 1 < p.verts.length),
      ¬ (p.verts[i]'(by omega) = some v ∧ p.verts[i + 1]'hi = none) := by
  intro i hi ⟨h0, h1⟩
  have hlen := hamPath_length v p
  have hnd := List.nodup_iff_injective_getElem.mp p.nodup
  have hne : p.verts ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  -- Since `none` is the last element and `p.verts` is nodup, `i + 1 = p.verts.length - 1`.
  have hlast_eq : p.verts[p.verts.length - 1]'(by omega) = none := by
    have h := p.last_eq
    rw [List.getLast?_eq_getLast p.verts hne] at h
    rw [← List.getLast_eq_getElem p.verts hne]
    exact Option.some.inj h
  have hlast_idx : i + 1 = p.verts.length - 1 := by
    have heq : (⟨i + 1, hi⟩ : Fin p.verts.length) = ⟨p.verts.length - 1, by omega⟩ :=
      hnd (by simpa [hlast_eq] using h1)
    exact congrArg Fin.val heq
  -- Since `some v` is at index 0 and `p.verts` is nodup, `i = 0`.
  have hfirst_eq : p.verts[0]'(by omega) = some v := by
    have hh := p.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj hh
  have hfirst_idx : i = 0 := by
    have heq : (⟨i, by omega⟩ : Fin p.verts.length) = ⟨0, by omega⟩ :=
      hnd (by simpa [hfirst_eq] using h0)
    exact congrArg Fin.val heq
  omega

/-- Exact weight preservation under the vertex-duplication bijection for every `|V| ≥ 2`. -/
theorem hamCycleToPath_cost [DecidableEq V] (d : V → V → ℝ) (v : V) (η : ℝ)
    (hcard : 2 ≤ Fintype.card V) (c : HamCycle V v) :
    pathCost (dupDist d v η) (hamCycleToPath v c).verts = cycleCost d v c.verts := by
  unfold hamCycleToPath cycleCost
  apply pathCost_map_some_append_none
  intro u hu
  have hl := hamCycle_length v c
  cases hv : c.verts with
  | nil => rw [hv] at hu; simp at hu
  | cons a rest =>
    have ha : a = v := by
      have hh := c.head_eq; rw [hv] at hh; exact Option.some.inj hh
    cases rest with
    | nil =>
      rw [hv] at hl
      simp at hl
      omega
    | cons b bs =>
      have hmem : u ∈ b :: bs := by
        have hu' : (b :: bs).getLast? = some u := by simpa [hv] using hu
        have hne : (b :: bs) ≠ [] := List.cons_ne_nil b bs
        rw [List.getLast?_eq_getLast (b :: bs) hne] at hu'
        rw [← Option.some.inj hu']
        exact List.getLast_mem hne
      have hnd := c.nodup
      rw [hv, List.nodup_cons] at hnd
      intro heq
      rw [heq, ← ha] at hmem
      exact hnd.1 hmem

/-- Exact optimum correspondence: Metric TSP on `(V, d)` and specified-endpoint `(some v, none)`
    Metric Path TSP on `(Option V, dupDist d v η)` have the exact same feasible tour costs. -/
theorem path_tsp_cost_equiv [DecidableEq V] (d : V → V → ℝ) (v : V) (η : ℝ)
    (hcard : 2 ≤ Fintype.card V) (B : ℝ) :
    (∃ c : HamCycle V v, cycleCost d v c.verts ≤ B) ↔
    (∃ p : HamPath V v, pathCost (dupDist d v η) p.verts ≤ B) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨hamCycleToPath v c, ?_⟩
    rw [hamCycleToPath_cost d v η hcard c]
    exact hc
  · rintro ⟨p, hp⟩
    refine ⟨(hamCycleEquivHamPath v hcard).symm p, ?_⟩
    have hcost := hamCycleToPath_cost d v η hcard ((hamCycleEquivHamPath v hcard).symm p)
    have hinv : hamCycleToPath v ((hamCycleEquivHamPath v hcard).symm p) = p :=
      (hamCycleEquivHamPath v hcard).apply_symm_apply p
    rw [hinv] at hcost
    linarith

end Bijection

end MathForgeTsp
