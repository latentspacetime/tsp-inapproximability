/-
  MathForgeTsp/GraphMinimalCut.lean
  Concrete finite bi-cycle graph `(V_0, V_1, C, Ch, pi)` with concrete `Finset` cuts `S`:
    - Concrete Metric TSP Lemma 2.1 + Lever 1A all-vertex `0-1-0` minimal-cut pruning
    - Concrete ATSP `(1, 3, 1)` minimal-cut pruning
    - Deterministic corner bounds (`27/56 * eps1 ≤ xA + xB ≤ 25/14` and `eps1/2 ≤ x ≤ 9/10`)
    - Exact uniform-bijection matching probability `a! * (N - a)! / N! = 1 / Nat.choose N a`

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MathForgeTsp

-- ============================================================================
-- 1. CONCRETE FINITE BI-CYCLE GRAPH & FINSET CUT FUNCTIONALS
-- ============================================================================

/-- Concrete finite bi-cycle amplifier graph on two cycles `V_0 = {false} × ZMod L` and
    `V_1 = {true} × ZMod L` of length `L ≥ 3`, contact predicate `isContact`, and
    checker matching bijection `pi : Equiv.Perm (ZMod L)` preserving the checker set. -/
structure BiCycleGraph (L : ℕ) where
  hL : 3 ≤ L
  isContact : ZMod L → Bool
  pi : Equiv.Perm (ZMod L)
  pi_preserves_contact : ∀ i : ZMod L, isContact (pi i) = isContact i

namespace BiCycleGraph

variable {L : ℕ}

/-- `NeZero L` instance from `3 ≤ L`. -/
lemma neZero (G : BiCycleGraph L) : NeZero L := ⟨by have := G.hL; omega⟩

/-- Number of cycle cut edges on cycle `b` (`false` = `V_0`, `true` = `V_1`) for a concrete `Finset` cut `S`. -/
def cycleCutOn (G : BiCycleGraph L) (b : Bool) (S : Finset (Bool × ZMod L)) : ℕ :=
  letI : NeZero L := G.neZero
  (Finset.univ.filter (fun i : ZMod L => ((b, i) ∈ S) ≠ ((b, i + 1) ∈ S))).card

/-- Total cycle cut edges across both cycles `V_0` and `V_1`. -/
def cycleCut (G : BiCycleGraph L) (S : Finset (Bool × ZMod L)) : ℕ :=
  G.cycleCutOn false S + G.cycleCutOn true S

/-- Number of cut matching edges between checker `(false, i)` and `(true, pi i)`. -/
def matchCut (G : BiCycleGraph L) (S : Finset (Bool × ZMod L)) : ℕ :=
  letI : NeZero L := G.neZero
  (Finset.univ.filter (fun i : ZMod L =>
    G.isContact i = false ∧ (((false, i) ∈ S) ≠ ((true, G.pi i) ∈ S)))).card

/-- Number of contacts in `S` across both cycles. -/
def contactCount (G : BiCycleGraph L) (S : Finset (Bool × ZMod L)) : ℕ :=
  (S.filter (fun v => G.isContact v.2 = true)).card

/-- Total number of contacts per cycle. -/
def contactsPerCycle (G : BiCycleGraph L) : ℕ :=
  letI : NeZero L := G.neZero
  (Finset.univ.filter (fun i : ZMod L => G.isContact i = true)).card

/-- Metric TSP amplifier deficit (`w_cycle = 1, w_match = 2, w_contact = 2`). -/
def deficitMetric (G : BiCycleGraph L) (S : Finset (Bool × ZMod L)) : ℤ :=
  (G.cycleCut S : ℤ) + 2 * (G.matchCut S : ℤ) - 2 * (G.contactCount S : ℤ)

/-- ATSP amplifier deficit (`w_cycle = 1, w_match = 3, w_contact = 1`). -/
def deficitAtsp (G : BiCycleGraph L) (S : Finset (Bool × ZMod L)) : ℤ :=
  (G.cycleCut S : ℤ) + 3 * (G.matchCut S : ℤ) - (G.contactCount S : ℤ)

/-- Strict lexicographic ordering on `(deficit, contactCount, |S|)` for Metric TSP. -/
def lexBetterMetric (G : BiCycleGraph L) (S' S : Finset (Bool × ZMod L)) : Prop :=
  G.deficitMetric S' < G.deficitMetric S ∨
  (G.deficitMetric S' = G.deficitMetric S ∧ G.contactCount S' < G.contactCount S) ∨
  (G.deficitMetric S' = G.deficitMetric S ∧ G.contactCount S' = G.contactCount S ∧ S'.card < S.card)

/-- Strict lexicographic ordering on `(deficit, contactCount, |S|)` for ATSP. -/
def lexBetterAtsp (G : BiCycleGraph L) (S' S : Finset (Bool × ZMod L)) : Prop :=
  G.deficitAtsp S' < G.deficitAtsp S ∨
  (G.deficitAtsp S' = G.deficitAtsp S ∧ G.contactCount S' < G.contactCount S) ∨
  (G.deficitAtsp S' = G.deficitAtsp S ∧ G.contactCount S' = G.contactCount S ∧ S'.card < S.card)

-- ============================================================================
-- 2. ELEMENTARY CYCLE-TOGGLE AND MATCH-TOGGLE LEMMAS ON CONCRETE FINSETS
-- ============================================================================

private lemma zmod_add_one_ne_self (G : BiCycleGraph L) (i : ZMod L) :
    i + 1 ≠ i := by
  haveI : NeZero L := G.neZero
  intro h
  have h1 : (1 : ZMod L) = 0 := by
    have := sub_eq_zero.mpr h
    simpa using this
  have hL1 : L = 1 := by
    have hchar := (ZMod.natCast_zmod_eq_zero_iff_dvd 1 L).mp (by simpa using h1)
    exact Nat.eq_one_of_dvd_one hchar
  have := G.hL
  omega

private lemma zmod_sub_one_ne_self (G : BiCycleGraph L) (i : ZMod L) :
    i - 1 ≠ i := by
  intro h
  apply zmod_add_one_ne_self G (i - 1)
  simpa [sub_add_cancel] using h.symm

private lemma zmod_sub_one_ne_add_one (G : BiCycleGraph L) (i : ZMod L) :
    i - 1 ≠ i + 1 := by
  haveI : NeZero L := G.neZero
  intro h
  have h2 : (2 : ZMod L) = 0 := by
    have : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr h.symm
    have hring : (i + 1) - (i - 1) = (2 : ZMod L) := by ring
    rwa [hring] at this
  have hdvd : L ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 L).mp (by simpa using h2)
  have hle : L ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have := G.hL
  omega

/-- Helper: comparing cardinalities of two filtered `Finset`s over `ZMod L` that agree outside `{a, b}`. -/
private lemma filter_card_diff_two (G : BiCycleGraph L)
    (P Q : ZMod L → Prop) [DecidablePred P] [DecidablePred Q]
    (a b : ZMod L) (hab : a ≠ b)
    (hagree : ∀ x : ZMod L, x ≠ a → x ≠ b → (P x ↔ Q x)) :
    letI : NeZero L := G.neZero
    (Finset.univ.filter P).card + (if Q a then 1 else 0) + (if Q b then 1 else 0) =
    (Finset.univ.filter Q).card + (if P a then 1 else 0) + (if P b then 1 else 0) := by
  haveI : NeZero L := G.neZero
  set pair : Finset (ZMod L) := {a, b}
  have hsplit : ∀ (R : ZMod L → Prop) [DecidablePred R],
      (Finset.univ.filter R).card =
      ((Finset.univ \ pair).filter R).card + (if R a then 1 else 0) + (if R b then 1 else 0) := by
    intro R _
    have hdisj : Disjoint (Finset.univ \ pair) pair := Finset.sdiff_disjoint
    have hunion : (Finset.univ \ pair) ∪ pair = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hfu : Finset.univ.filter R = ((Finset.univ \ pair).filter R) ∪ (pair.filter R) := by
      rw [← Finset.filter_union, hunion]
    have hfd : Disjoint ((Finset.univ \ pair).filter R) (pair.filter R) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    rw [hfu, Finset.card_union_of_disjoint hfd]
    have hpair : (pair.filter R).card = (if R a then 1 else 0) + (if R b then 1 else 0) := by
      have ha_not : a ∉ ({b} : Finset (ZMod L)) := by simp [hab]
      change (({a, b} : Finset (ZMod L)).filter R).card = _
      rw [Finset.filter_insert, Finset.filter_singleton]
      split_ifs with hRa hRb
      · rw [Finset.card_insert_of_not_mem (by simp [hab]), Finset.card_singleton]
      · simp
      · simp
      · simp
    omega
  have hrest : (Finset.univ \ pair).filter P = (Finset.univ \ pair).filter Q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, pair,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨hxa, hxb⟩, hPx⟩
      exact ⟨⟨hxa, hxb⟩, (hagree x hxa hxb).mp hPx⟩
    · rintro ⟨⟨hxa, hxb⟩, hQx⟩
      exact ⟨⟨hxa, hxb⟩, (hagree x hxa hxb).mpr hQx⟩
  have hP := hsplit P
  have hQ := hsplit Q
  rw [hrest] at hP
  omega

/-- Erasing a vertex on cycle `!b` does not change `cycleCutOn b`. -/
lemma cycleCutOn_erase_other (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) :
    G.cycleCutOn b (S.erase (!b, i)) = G.cycleCutOn b S := by
  haveI : NeZero L := G.neZero
  unfold cycleCutOn
  congr 1
  ext x
  have hne : ∀ y : ZMod L, (b, y) ≠ (!b, i) := by
    intro y h
    have hb : b = !b := congrArg Prod.fst h
    cases b <;> simp at hb
  simp [hne]

/-- Inserting a vertex on cycle `!b` does not change `cycleCutOn b`. -/
lemma cycleCutOn_insert_other (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) :
    G.cycleCutOn b (insert (!b, i) S) = G.cycleCutOn b S := by
  haveI : NeZero L := G.neZero
  unfold cycleCutOn
  congr 1
  ext x
  have hne : ∀ y : ZMod L, (b, y) ≠ (!b, i) := by
    intro y h
    have hb : b = !b := congrArg Prod.fst h
    cases b <;> simp at hb
  simp [hne]

/-- Erasing any vertex `(b, i)` increases `cycleCutOn b` by at most `2`. -/
lemma cycleCutOn_erase_le (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) :
    G.cycleCutOn b (S.erase (b, i)) ≤ G.cycleCutOn b S + 2 := by
  haveI : NeZero L := G.neZero
  have hab : i - 1 ≠ i := zmod_sub_one_ne_self G i
  have hdiff := filter_card_diff_two G
    (fun x : ZMod L => ((b, x) ∈ S.erase (b, i)) ≠ ((b, x + 1) ∈ S.erase (b, i)))
    (fun x : ZMod L => ((b, x) ∈ S) ≠ ((b, x + 1) ∈ S))
    (i - 1) i hab (by
      intro x hx1 hx2
      have h1 : (b, x) ≠ (b, i) := fun h => hx2 (congrArg Prod.snd h)
      have h2 : (b, x + 1) ≠ (b, i) := by
        intro h
        apply hx1
        have := congrArg Prod.snd h
        have : x = i - 1 := eq_sub_of_add_eq this
        exact this
      simp [h1, h2])
  unfold cycleCutOn
  split_ifs at hdiff <;> omega

/-- Erasing a `0-1-0` vertex `(b, i) ∈ S` (both cycle neighbors outside `S`) decreases `cycleCutOn b` by exactly `2`. -/
lemma cycleCutOn_erase_010 (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L))
    (hin : (b, i) ∈ S) (hprev : (b, i - 1) ∉ S) (hnext : (b, i + 1) ∉ S) :
    G.cycleCutOn b (S.erase (b, i)) + 2 = G.cycleCutOn b S := by
  haveI : NeZero L := G.neZero
  have hab : i - 1 ≠ i := zmod_sub_one_ne_self G i
  have hdiff := filter_card_diff_two G
    (fun x : ZMod L => ((b, x) ∈ S.erase (b, i)) ≠ ((b, x + 1) ∈ S.erase (b, i)))
    (fun x : ZMod L => ((b, x) ∈ S) ≠ ((b, x + 1) ∈ S))
    (i - 1) i hab (by
      intro x hx1 hx2
      have h1 : (b, x) ≠ (b, i) := fun h => hx2 (congrArg Prod.snd h)
      have h2 : (b, x + 1) ≠ (b, i) := by
        intro h
        apply hx1
        have := congrArg Prod.snd h
        exact eq_sub_of_add_eq this
      simp [h1, h2])
  have hp1 : ¬ (((b, i - 1) ∈ S.erase (b, i)) ≠ ((b, i - 1 + 1) ∈ S.erase (b, i))) := by
    simp [hprev, sub_add_cancel]
  have hp2 : ¬ (((b, i) ∈ S.erase (b, i)) ≠ ((b, i + 1) ∈ S.erase (b, i))) := by
    simp [hnext]
  have hq1 : ((b, i - 1) ∈ S) ≠ ((b, i - 1 + 1) ∈ S) := by
    simp [hprev, hin, sub_add_cancel]
  have hq2 : ((b, i) ∈ S) ≠ ((b, i + 1) ∈ S) := by
    simp [hin, hnext]
  rw [if_pos hq1, if_pos hq2, if_neg hp1, if_neg hp2] at hdiff
  unfold cycleCutOn
  omega

/-- Inserting a `1-0-1` vertex `(b, i) ∉ S` (both cycle neighbors inside `S`) decreases `cycleCutOn b` by exactly `2`. -/
lemma cycleCutOn_insert_101 (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L))
    (hout : (b, i) ∉ S) (hprev : (b, i - 1) ∈ S) (hnext : (b, i + 1) ∈ S) :
    G.cycleCutOn b (insert (b, i) S) + 2 = G.cycleCutOn b S := by
  haveI : NeZero L := G.neZero
  have hab : i - 1 ≠ i := zmod_sub_one_ne_self G i
  have hdiff := filter_card_diff_two G
    (fun x : ZMod L => ((b, x) ∈ insert (b, i) S) ≠ ((b, x + 1) ∈ insert (b, i) S))
    (fun x : ZMod L => ((b, x) ∈ S) ≠ ((b, x + 1) ∈ S))
    (i - 1) i hab (by
      intro x hx1 hx2
      have h1 : (b, x) ≠ (b, i) := fun h => hx2 (congrArg Prod.snd h)
      have h2 : (b, x + 1) ≠ (b, i) := by
        intro h
        apply hx1
        have := congrArg Prod.snd h
        exact eq_sub_of_add_eq this
      simp [h1, h2])
  have hp1 : ¬ (((b, i - 1) ∈ insert (b, i) S) ≠ ((b, i - 1 + 1) ∈ insert (b, i) S)) := by
    simp [hprev, sub_add_cancel]
  have hp2 : ¬ (((b, i) ∈ insert (b, i) S) ≠ ((b, i + 1) ∈ insert (b, i) S)) := by
    simp [hnext]
  have hq1 : ((b, i - 1) ∈ S) ≠ ((b, i - 1 + 1) ∈ S) := by
    simp [hprev, hout, sub_add_cancel]
  have hq2 : ((b, i) ∈ S) ≠ ((b, i + 1) ∈ S) := by
    simp [hout, hnext]
  rw [if_pos hq1, if_pos hq2, if_neg hp1, if_neg hp2] at hdiff
  unfold cycleCutOn
  omega

/-- Helper: comparing cardinalities of two filtered `Finset`s over `ZMod L` that agree outside `{a}`. -/
private lemma filter_card_diff_one (G : BiCycleGraph L)
    (P Q : ZMod L → Prop) [DecidablePred P] [DecidablePred Q]
    (a : ZMod L)
    (hagree : ∀ x : ZMod L, x ≠ a → (P x ↔ Q x)) :
    letI : NeZero L := G.neZero
    (Finset.univ.filter P).card + (if Q a then 1 else 0) =
    (Finset.univ.filter Q).card + (if P a then 1 else 0) := by
  haveI : NeZero L := G.neZero
  have hsplit : ∀ (R : ZMod L → Prop) [DecidablePred R],
      (Finset.univ.filter R).card =
      ((Finset.univ.erase a).filter R).card + (if R a then 1 else 0) := by
    intro R _
    have hmem : a ∈ (Finset.univ : Finset (ZMod L)) := Finset.mem_univ a
    have hunion : insert a (Finset.univ.erase a) = Finset.univ := Finset.insert_erase hmem
    conv_lhs => rw [← hunion, Finset.filter_insert]
    split_ifs with hRa
    · rw [Finset.card_insert_of_not_mem (by simp)]
    · simp
  have hrest : (Finset.univ.erase a).filter P = (Finset.univ.erase a).filter Q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hxa, hPx⟩ => ⟨hxa, (hagree x hxa).mp hPx⟩,
           fun ⟨hxa, hQx⟩ => ⟨hxa, (hagree x hxa).mpr hQx⟩⟩
  have hP := hsplit P
  have hQ := hsplit Q
  rw [hrest] at hP
  omega

/-- Toggling a contact leaves `matchCut` unchanged. -/
lemma matchCut_erase_contact (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) (hc : G.isContact i = true) :
    G.matchCut (S.erase (b, i)) = G.matchCut S := by
  haveI : NeZero L := G.neZero
  unfold matchCut
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    have h1 : (false, x) ≠ (b, i) := by
      intro h; have hs : x = i := congrArg Prod.snd h; rw [hs, hc] at hx; simp at hx
    have h2 : (true, G.pi x) ≠ (b, i) := by
      intro h; have hs : G.pi x = i := congrArg Prod.snd h
      have hpx := G.pi_preserves_contact x; rw [hs, hc] at hpx; simp [hx] at hpx
    simpa [h1, h2] using hne
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    have h1 : (false, x) ≠ (b, i) := by
      intro h; have hs : x = i := congrArg Prod.snd h; rw [hs, hc] at hx; simp at hx
    have h2 : (true, G.pi x) ≠ (b, i) := by
      intro h; have hs : G.pi x = i := congrArg Prod.snd h
      have hpx := G.pi_preserves_contact x; rw [hs, hc] at hpx; simp [hx] at hpx
    simpa [h1, h2] using hne

lemma matchCut_insert_contact (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) (hc : G.isContact i = true) :
    G.matchCut (insert (b, i) S) = G.matchCut S := by
  haveI : NeZero L := G.neZero
  unfold matchCut
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    have h1 : (false, x) ≠ (b, i) := by
      intro h; have hs : x = i := congrArg Prod.snd h; rw [hs, hc] at hx; simp at hx
    have h2 : (true, G.pi x) ≠ (b, i) := by
      intro h; have hs : G.pi x = i := congrArg Prod.snd h
      have hpx := G.pi_preserves_contact x; rw [hs, hc] at hpx; simp [hx] at hpx
    simpa [h1, h2] using hne
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    have h1 : (false, x) ≠ (b, i) := by
      intro h; have hs : x = i := congrArg Prod.snd h; rw [hs, hc] at hx; simp at hx
    have h2 : (true, G.pi x) ≠ (b, i) := by
      intro h; have hs : G.pi x = i := congrArg Prod.snd h
      have hpx := G.pi_preserves_contact x; rw [hs, hc] at hpx; simp [hx] at hpx
    simpa [h1, h2] using hne

/-- Deleting a mismatched checker `(false, i) ∈ S` (with `(true, pi i) ∉ S`) decreases `matchCut` by `1`. -/
lemma matchCut_erase_mismatch_false (G : BiCycleGraph L) (i : ZMod L)
    (S : Finset (Bool × ZMod L))
    (hch : G.isContact i = false) (hin : (false, i) ∈ S) (hout : (true, G.pi i) ∉ S) :
    G.matchCut (S.erase (false, i)) + 1 = G.matchCut S := by
  haveI : NeZero L := G.neZero
  have hdiff := filter_card_diff_one G
    (fun x : ZMod L => G.isContact x = false ∧ (((false, x) ∈ S.erase (false, i)) ≠ ((true, G.pi x) ∈ S.erase (false, i))))
    (fun x : ZMod L => G.isContact x = false ∧ (((false, x) ∈ S) ≠ ((true, G.pi x) ∈ S)))
    i (by
      intro x hxi
      have h1 : (false, x) ≠ (false, i) := fun h => hxi (congrArg Prod.snd h)
      have h2 : (true, G.pi x) ≠ (false, i) := by simp
      simp [h1, h2])
  have hp : ¬ (G.isContact i = false ∧ (((false, i) ∈ S.erase (false, i)) ≠ ((true, G.pi i) ∈ S.erase (false, i)))) := by
    simp [hout]
  have hq : G.isContact i = false ∧ (((false, i) ∈ S) ≠ ((true, G.pi i) ∈ S)) := by
    simp [hch, hin, hout]
  rw [if_pos hq, if_neg hp] at hdiff
  unfold matchCut
  omega

/-- Deleting a mismatched checker `(true, pi i) ∈ S` (with `(false, i) ∉ S`) decreases `matchCut` by `1`. -/
lemma matchCut_erase_mismatch_true (G : BiCycleGraph L) (i : ZMod L)
    (S : Finset (Bool × ZMod L))
    (hch : G.isContact i = false) (hout : (false, i) ∉ S) (hin : (true, G.pi i) ∈ S) :
    G.matchCut (S.erase (true, G.pi i)) + 1 = G.matchCut S := by
  haveI : NeZero L := G.neZero
  have hdiff := filter_card_diff_one G
    (fun x : ZMod L => G.isContact x = false ∧ (((false, x) ∈ S.erase (true, G.pi i)) ≠ ((true, G.pi x) ∈ S.erase (true, G.pi i))))
    (fun x : ZMod L => G.isContact x = false ∧ (((false, x) ∈ S) ≠ ((true, G.pi x) ∈ S)))
    i (by
      intro x hxi
      have h1 : (false, x) ≠ (true, G.pi i) := by simp
      have h2 : (true, G.pi x) ≠ (true, G.pi i) := fun h => hxi (G.pi.injective (congrArg Prod.snd h))
      simp [h1, h2])
  have hp : ¬ (G.isContact i = false ∧ (((false, i) ∈ S.erase (true, G.pi i)) ≠ ((true, G.pi i) ∈ S.erase (true, G.pi i)))) := by
    simp [hout]
  have hq : G.isContact i = false ∧ (((false, i) ∈ S) ≠ ((true, G.pi i) ∈ S)) := by
    simp [hch, hin, hout]
  rw [if_pos hq, if_neg hp] at hdiff
  unfold matchCut
  omega

/-- Deleting a matched checker pair `{(false, i), (true, pi i)} ⊆ S` preserves `matchCut`. -/
lemma matchCut_erase_pair (G : BiCycleGraph L) (i : ZMod L)
    (S : Finset (Bool × ZMod L))
    (hin0 : (false, i) ∈ S) (hin1 : (true, G.pi i) ∈ S) :
    G.matchCut ((S.erase (false, i)).erase (true, G.pi i)) = G.matchCut S := by
  haveI : NeZero L := G.neZero
  unfold matchCut
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hxi : x = i
  · subst hxi
    simp [hin0, hin1]
  · have h1 : (false, x) ≠ (false, i) := fun h => hxi (congrArg Prod.snd h)
    have h2 : (true, G.pi x) ≠ (true, G.pi i) := fun h => hxi (G.pi.injective (congrArg Prod.snd h))
    simp [h1, h2]

lemma contactCount_erase_checker (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) (hch : G.isContact i = false) :
    G.contactCount (S.erase (b, i)) = G.contactCount S := by
  unfold contactCount
  congr 1
  ext ⟨b', x⟩
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hmem⟩, hc⟩; exact ⟨hmem, hc⟩
  · rintro ⟨hmem, hc⟩
    refine ⟨⟨?_, hmem⟩, hc⟩
    intro h
    have hx : x = i := congrArg Prod.snd h
    rw [hx, hch] at hc
    simp at hc

lemma contactCount_erase_contact (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) (hin : (b, i) ∈ S) (hc : G.isContact i = true) :
    G.contactCount (S.erase (b, i)) + 1 = G.contactCount S := by
  unfold contactCount
  have hmem : (b, i) ∈ S.filter (fun v => G.isContact v.2 = true) :=
    Finset.mem_filter.mpr ⟨hin, hc⟩
  have heq : (S.erase (b, i)).filter (fun v => G.isContact v.2 = true) =
      (S.filter (fun v => G.isContact v.2 = true)).erase (b, i) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (S.filter (fun v => G.isContact v.2 = true)).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

lemma contactCount_insert_contact (G : BiCycleGraph L) (b : Bool) (i : ZMod L)
    (S : Finset (Bool × ZMod L)) (hout : (b, i) ∉ S) (hc : G.isContact i = true) :
    G.contactCount (insert (b, i) S) = G.contactCount S + 1 := by
  unfold contactCount
  rw [Finset.filter_insert, if_pos hc, Finset.card_insert_of_not_mem]
  simp [hout]

-- ============================================================================
-- 3. CONCRETE METRIC TSP LEMMA 2.1 + LEVER 1A & ATSP (1,3,1) PRUNING THEOREMS
-- ============================================================================

/-- Concrete Metric Lemma 2.1(1): deleting a mismatched checker strictly improves `(Delta, |S cap C|, |S|)`. -/
theorem metric_mincut_no_matchCut_false (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin : (false, i) ∈ S) (hout : (true, G.pi i) ∉ S) :
    G.lexBetterMetric (S.erase (false, i)) S := by
  have hc0 := G.cycleCutOn_erase_le false i S
  have hc1 : G.cycleCutOn true (S.erase (false, i)) = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hm := G.matchCut_erase_mismatch_false i S hch hin hout
  have hco := G.contactCount_erase_checker false i S hch
  have hcard : (S.erase (false, i)).card < S.card := Finset.card_erase_lt_of_mem hin
  unfold lexBetterMetric deficitMetric cycleCut
  by_cases hlt : G.cycleCutOn false (S.erase (false, i)) < G.cycleCutOn false S + 2
  · left; omega
  · right; right; omega

theorem metric_mincut_no_matchCut_true (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hout : (false, i) ∉ S) (hin : (true, G.pi i) ∈ S) :
    G.lexBetterMetric (S.erase (true, G.pi i)) S := by
  have hch' : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hc0 : G.cycleCutOn false (S.erase (true, G.pi i)) = G.cycleCutOn false S :=
    G.cycleCutOn_erase_other false (G.pi i) S
  have hc1 := G.cycleCutOn_erase_le true (G.pi i) S
  have hm := G.matchCut_erase_mismatch_true i S hch hout hin
  have hco := G.contactCount_erase_checker true (G.pi i) S hch'
  have hcard : (S.erase (true, G.pi i)).card < S.card := Finset.card_erase_lt_of_mem hin
  unfold lexBetterMetric deficitMetric cycleCut
  by_cases hlt : G.cycleCutOn true (S.erase (true, G.pi i)) < G.cycleCutOn true S + 2
  · left; omega
  · right; right; omega

/-- Concrete Metric Lemma 2.1(2a): deleting a `0-1-0` contact preserves `Delta` and shrinks `|S cap C|`. -/
theorem metric_mincut_no_010_contact (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (b : Bool) (i : ZMod L) (hc : G.isContact i = true)
    (hin : (b, i) ∈ S) (hprev : (b, i - 1) ∉ S) (hnext : (b, i + 1) ∉ S) :
    G.lexBetterMetric (S.erase (b, i)) S := by
  have hcb := G.cycleCutOn_erase_010 b i S hin hprev hnext
  have hco_other : G.cycleCutOn (!b) (S.erase (b, i)) = G.cycleCutOn (!b) S := by
    have h := G.cycleCutOn_erase_other (!b) i S
    simpa using h
  have hm := G.matchCut_erase_contact b i S hc
  have hcc := G.contactCount_erase_contact b i S hin hc
  unfold lexBetterMetric deficitMetric cycleCut
  cases b
  · simp only [Bool.not_false] at hco_other; right; left; omega
  · simp only [Bool.not_true] at hco_other; right; left; omega

/-- Concrete Metric Lemma 2.1(2b): inserting a `1-0-1` contact strictly decreases `Delta` by `4`. -/
theorem metric_mincut_no_101_contact (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (b : Bool) (i : ZMod L) (hc : G.isContact i = true)
    (hout : (b, i) ∉ S) (hprev : (b, i - 1) ∈ S) (hnext : (b, i + 1) ∈ S) :
    G.deficitMetric (insert (b, i) S) = G.deficitMetric S - 4 ∧
    G.lexBetterMetric (insert (b, i) S) S := by
  have hcb := G.cycleCutOn_insert_101 b i S hout hprev hnext
  have hco_other : G.cycleCutOn (!b) (insert (b, i) S) = G.cycleCutOn (!b) S := by
    have h := G.cycleCutOn_insert_other (!b) i S
    simpa using h
  have hm := G.matchCut_insert_contact b i S hc
  have hcc := G.contactCount_insert_contact b i S hout hc
  unfold lexBetterMetric deficitMetric cycleCut
  cases b
  · simp only [Bool.not_false] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩
  · simp only [Bool.not_true] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩

/-- Concrete Metric Lemma 2.1(3) (Lever 1A all-vertex `0-1-0` pruning):
    deleting a matched `0-1-0` checker pair `{(false, i), (true, pi i)}` strictly improves `(Delta, |S cap C|, |S|)`. -/
theorem metric_mincut_no_010_checker_false (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin0 : (false, i) ∈ S) (hin1 : (true, G.pi i) ∈ S)
    (hprev : (false, i - 1) ∉ S) (hnext : (false, i + 1) ∉ S) :
    G.lexBetterMetric ((S.erase (false, i)).erase (true, G.pi i)) S := by
  set S1 := S.erase (false, i)
  set S2 := S1.erase (true, G.pi i)
  have hch1 : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hc0_step1 : G.cycleCutOn false S1 + 2 = G.cycleCutOn false S :=
    G.cycleCutOn_erase_010 false i S hin0 hprev hnext
  have hc0_step2 : G.cycleCutOn false S2 = G.cycleCutOn false S1 :=
    G.cycleCutOn_erase_other false (G.pi i) S1
  have hc1_step1 : G.cycleCutOn true S1 = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hc1_step2 : G.cycleCutOn true S2 ≤ G.cycleCutOn true S1 + 2 :=
    G.cycleCutOn_erase_le true (G.pi i) S1
  have hm : G.matchCut S2 = G.matchCut S := G.matchCut_erase_pair i S hin0 hin1
  have hco1 : G.contactCount S1 = G.contactCount S := G.contactCount_erase_checker false i S hch
  have hco2 : G.contactCount S2 = G.contactCount S1 := G.contactCount_erase_checker true (G.pi i) S1 hch1
  have hmem1 : (true, G.pi i) ∈ S1 := Finset.mem_erase.mpr ⟨by simp, hin1⟩
  have hcard : S2.card < S.card :=
    lt_trans (Finset.card_erase_lt_of_mem hmem1) (Finset.card_erase_lt_of_mem hin0)
  unfold lexBetterMetric deficitMetric cycleCut
  by_cases hlt : G.cycleCutOn true S2 < G.cycleCutOn true S + 2
  · left; omega
  · right; right; omega

theorem metric_mincut_no_010_checker_true (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin0 : (false, i) ∈ S) (hin1 : (true, G.pi i) ∈ S)
    (hprev : (true, G.pi i - 1) ∉ S) (hnext : (true, G.pi i + 1) ∉ S) :
    G.lexBetterMetric ((S.erase (false, i)).erase (true, G.pi i)) S := by
  set S1 := S.erase (false, i)
  set S2 := S1.erase (true, G.pi i)
  have hch1 : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hmem1 : (true, G.pi i) ∈ S1 := Finset.mem_erase.mpr ⟨by simp, hin1⟩
  have hprev1 : (true, G.pi i - 1) ∉ S1 := fun h => hprev (Finset.mem_of_mem_erase h)
  have hnext1 : (true, G.pi i + 1) ∉ S1 := fun h => hnext (Finset.mem_of_mem_erase h)
  have hc0_step1 : G.cycleCutOn false S1 ≤ G.cycleCutOn false S + 2 :=
    G.cycleCutOn_erase_le false i S
  have hc0_step2 : G.cycleCutOn false S2 = G.cycleCutOn false S1 :=
    G.cycleCutOn_erase_other false (G.pi i) S1
  have hc1_step1 : G.cycleCutOn true S1 = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hc1_step2 : G.cycleCutOn true S2 + 2 = G.cycleCutOn true S1 :=
    G.cycleCutOn_erase_010 true (G.pi i) S1 hmem1 hprev1 hnext1
  have hm : G.matchCut S2 = G.matchCut S := G.matchCut_erase_pair i S hin0 hin1
  have hco1 : G.contactCount S1 = G.contactCount S := G.contactCount_erase_checker false i S hch
  have hco2 : G.contactCount S2 = G.contactCount S1 := G.contactCount_erase_checker true (G.pi i) S1 hch1
  have hcard : S2.card < S.card :=
    lt_trans (Finset.card_erase_lt_of_mem hmem1) (Finset.card_erase_lt_of_mem hin0)
  unfold lexBetterMetric deficitMetric cycleCut
  by_cases hlt : G.cycleCutOn false S1 < G.cycleCutOn false S + 2
  · left; omega
  · right; right; omega

/-- Concrete ATSP `(1, 3, 1)` minimal-cut pruning: deleting a mismatched checker strictly decreases `deficitAtsp`. -/
theorem atsp_mincut_no_matchCut_false (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin : (false, i) ∈ S) (hout : (true, G.pi i) ∉ S) :
    G.deficitAtsp (S.erase (false, i)) < G.deficitAtsp S ∧
    G.lexBetterAtsp (S.erase (false, i)) S := by
  have hc0 := G.cycleCutOn_erase_le false i S
  have hc1 : G.cycleCutOn true (S.erase (false, i)) = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hm := G.matchCut_erase_mismatch_false i S hch hin hout
  have hco := G.contactCount_erase_checker false i S hch
  unfold lexBetterAtsp deficitAtsp cycleCut
  exact ⟨by omega, Or.inl (by omega)⟩

theorem atsp_mincut_no_matchCut_true (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hout : (false, i) ∉ S) (hin : (true, G.pi i) ∈ S) :
    G.deficitAtsp (S.erase (true, G.pi i)) < G.deficitAtsp S ∧
    G.lexBetterAtsp (S.erase (true, G.pi i)) S := by
  have hch' : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hc0 : G.cycleCutOn false (S.erase (true, G.pi i)) = G.cycleCutOn false S :=
    G.cycleCutOn_erase_other false (G.pi i) S
  have hc1 := G.cycleCutOn_erase_le true (G.pi i) S
  have hm := G.matchCut_erase_mismatch_true i S hch hout hin
  have hco := G.contactCount_erase_checker true (G.pi i) S hch'
  unfold lexBetterAtsp deficitAtsp cycleCut
  exact ⟨by omega, Or.inl (by omega)⟩

/-- Concrete ATSP `(1, 3, 1)` minimal-cut pruning: deleting a `0-1-0` contact strictly decreases `deficitAtsp` by `1`. -/
theorem atsp_mincut_no_010_contact (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (b : Bool) (i : ZMod L) (hc : G.isContact i = true)
    (hin : (b, i) ∈ S) (hprev : (b, i - 1) ∉ S) (hnext : (b, i + 1) ∉ S) :
    G.deficitAtsp (S.erase (b, i)) = G.deficitAtsp S - 1 ∧
    G.lexBetterAtsp (S.erase (b, i)) S := by
  have hcb := G.cycleCutOn_erase_010 b i S hin hprev hnext
  have hco_other : G.cycleCutOn (!b) (S.erase (b, i)) = G.cycleCutOn (!b) S := by
    have h := G.cycleCutOn_erase_other (!b) i S; simpa using h
  have hm := G.matchCut_erase_contact b i S hc
  have hcc := G.contactCount_erase_contact b i S hin hc
  unfold lexBetterAtsp deficitAtsp cycleCut
  cases b
  · simp only [Bool.not_false] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩
  · simp only [Bool.not_true] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩

/-- Concrete ATSP `(1, 3, 1)` minimal-cut pruning: inserting a `1-0-1` contact strictly decreases `deficitAtsp` by `3`. -/
theorem atsp_mincut_no_101_contact (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (b : Bool) (i : ZMod L) (hc : G.isContact i = true)
    (hout : (b, i) ∉ S) (hprev : (b, i - 1) ∈ S) (hnext : (b, i + 1) ∈ S) :
    G.deficitAtsp (insert (b, i) S) = G.deficitAtsp S - 3 ∧
    G.lexBetterAtsp (insert (b, i) S) S := by
  have hcb := G.cycleCutOn_insert_101 b i S hout hprev hnext
  have hco_other : G.cycleCutOn (!b) (insert (b, i) S) = G.cycleCutOn (!b) S := by
    have h := G.cycleCutOn_insert_other (!b) i S; simpa using h
  have hm := G.matchCut_insert_contact b i S hc
  have hcc := G.contactCount_insert_contact b i S hout hc
  unfold lexBetterAtsp deficitAtsp cycleCut
  cases b
  · simp only [Bool.not_false] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩
  · simp only [Bool.not_true] at hco_other; exact ⟨by omega, Or.inl (by omega)⟩

/-- Concrete ATSP `(1, 3, 1)` minimal-cut pruning: deleting a matched `0-1-0` checker pair strictly improves `lexBetterAtsp`. -/
theorem atsp_mincut_no_010_checker_false (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin0 : (false, i) ∈ S) (hin1 : (true, G.pi i) ∈ S)
    (hprev : (false, i - 1) ∉ S) (hnext : (false, i + 1) ∉ S) :
    G.lexBetterAtsp ((S.erase (false, i)).erase (true, G.pi i)) S := by
  set S1 := S.erase (false, i)
  set S2 := S1.erase (true, G.pi i)
  have hch1 : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hc0_step1 : G.cycleCutOn false S1 + 2 = G.cycleCutOn false S :=
    G.cycleCutOn_erase_010 false i S hin0 hprev hnext
  have hc0_step2 : G.cycleCutOn false S2 = G.cycleCutOn false S1 :=
    G.cycleCutOn_erase_other false (G.pi i) S1
  have hc1_step1 : G.cycleCutOn true S1 = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hc1_step2 : G.cycleCutOn true S2 ≤ G.cycleCutOn true S1 + 2 :=
    G.cycleCutOn_erase_le true (G.pi i) S1
  have hm : G.matchCut S2 = G.matchCut S := G.matchCut_erase_pair i S hin0 hin1
  have hco1 : G.contactCount S1 = G.contactCount S := G.contactCount_erase_checker false i S hch
  have hco2 : G.contactCount S2 = G.contactCount S1 := G.contactCount_erase_checker true (G.pi i) S1 hch1
  have hmem1 : (true, G.pi i) ∈ S1 := Finset.mem_erase.mpr ⟨by simp, hin1⟩
  have hcard : S2.card < S.card :=
    lt_trans (Finset.card_erase_lt_of_mem hmem1) (Finset.card_erase_lt_of_mem hin0)
  unfold lexBetterAtsp deficitAtsp cycleCut
  by_cases hlt : G.cycleCutOn true S2 < G.cycleCutOn true S + 2
  · left; omega
  · right; right; omega

theorem atsp_mincut_no_010_checker_true (G : BiCycleGraph L) (S : Finset (Bool × ZMod L))
    (i : ZMod L) (hch : G.isContact i = false)
    (hin0 : (false, i) ∈ S) (hin1 : (true, G.pi i) ∈ S)
    (hprev : (true, G.pi i - 1) ∉ S) (hnext : (true, G.pi i + 1) ∉ S) :
    G.lexBetterAtsp ((S.erase (false, i)).erase (true, G.pi i)) S := by
  set S1 := S.erase (false, i)
  set S2 := S1.erase (true, G.pi i)
  have hch1 : G.isContact (G.pi i) = false := by rw [G.pi_preserves_contact, hch]
  have hmem1 : (true, G.pi i) ∈ S1 := Finset.mem_erase.mpr ⟨by simp, hin1⟩
  have hprev1 : (true, G.pi i - 1) ∉ S1 := fun h => hprev (Finset.mem_of_mem_erase h)
  have hnext1 : (true, G.pi i + 1) ∉ S1 := fun h => hnext (Finset.mem_of_mem_erase h)
  have hc0_step1 : G.cycleCutOn false S1 ≤ G.cycleCutOn false S + 2 :=
    G.cycleCutOn_erase_le false i S
  have hc0_step2 : G.cycleCutOn false S2 = G.cycleCutOn false S1 :=
    G.cycleCutOn_erase_other false (G.pi i) S1
  have hc1_step1 : G.cycleCutOn true S1 = G.cycleCutOn true S :=
    G.cycleCutOn_erase_other true i S
  have hc1_step2 : G.cycleCutOn true S2 + 2 = G.cycleCutOn true S1 :=
    G.cycleCutOn_erase_010 true (G.pi i) S1 hmem1 hprev1 hnext1
  have hm : G.matchCut S2 = G.matchCut S := G.matchCut_erase_pair i S hin0 hin1
  have hco1 : G.contactCount S1 = G.contactCount S := G.contactCount_erase_checker false i S hch
  have hco2 : G.contactCount S2 = G.contactCount S1 := G.contactCount_erase_checker true (G.pi i) S1 hch1
  have hcard : S2.card < S.card :=
    lt_trans (Finset.card_erase_lt_of_mem hmem1) (Finset.card_erase_lt_of_mem hin0)
  unfold lexBetterAtsp deficitAtsp cycleCut
  by_cases hlt : G.cycleCutOn false S1 < G.cycleCutOn false S + 2
  · left; omega
  · right; right; omega

end BiCycleGraph

-- ============================================================================
-- 4. DETERMINISTIC CORNER BOUNDS (METRIC [10, 9, 9] & ATSP [5])
-- ============================================================================

/-- Metric TSP `[10, 9, 9]` deterministic corner bounds: `27/56 * eps1 ≤ xA + xB ≤ 25/14`. -/
theorem metric_corner_bounds (K eps1 xA xB : ℝ) (hK : 0 < K)
    (hLower : 3 * eps1 * K ≤ (4 / 9 : ℝ) * (14 * K * (xA + xB)))
    (hUpper : 3 * K ≤ 14 * K * (1 - xA) + 14 * K * (1 - xB)) :
    (27 / 56 : ℝ) * eps1 ≤ xA + xB ∧ xA + xB ≤ 25 / 14 := by
  constructor
  · nlinarith
  · nlinarith

/-- ATSP `[5]` deterministic corner bounds: `eps1 / 2 ≤ x ≤ 9 / 10`. -/
theorem atsp_corner_bounds (K eps1 x : ℝ) (hK : 0 < K)
    (hLower : eps1 * K ≤ (2 / 5 : ℝ) * (5 * K * x))
    (hUpper : K ≤ 2 * (5 * K * (1 - x))) :
    eps1 / 2 ≤ x ∧ x ≤ 9 / 10 := by
  constructor
  · nlinarith
  · nlinarith

-- ============================================================================
-- 5. UNIFORM-BIJECTION MATCHING PROBABILITY (`a! * (N - a)! / N! = 1 / C(N, a)`)
-- ============================================================================

private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  have e : α ≃ β := Fintype.equivOfCardEq h
  have e2 : (α ≃ β) ≃ Equiv.Perm α :=
    { toFun := fun f => f.trans e.symm
      invFun := fun p => p.trans e
      left_inv := fun f => by ext x; simp
      right_inv := fun p => by ext x; simp }
  rw [Fintype.card_congr e2, Fintype.card_perm]

/-- Exact count of permutations `π : Equiv.Perm (Fin N)` mapping `A` onto `B` when `|A| = |B| = a`:
    there are exactly `a! * (N - a)!` such permutations. -/
theorem card_perm_image_eq (N a : ℕ) (A B : Finset (Fin N))
    (hA : A.card = a) (hB : B.card = a) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => A.image π = B)).card =
    a.factorial * (N - a).factorial := by
  let S : Type := {π : Equiv.Perm (Fin N) // A.image π = B}
  let T : Type := ({x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B}) ×
                  ({x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B})
  have hmem_iff : ∀ (π : Equiv.Perm (Fin N)), A.image π = B →
      ∀ x : Fin N, π x ∈ B ↔ x ∈ A := by
    intro π hπ x
    rw [← hπ, Finset.mem_image]
    constructor
    · rintro ⟨x', hx', hxx'⟩
      exact (π.injective hxx') ▸ hx'
    · intro hx
      exact ⟨x, hx, rfl⟩
  let e : S ≃ T :=
    { toFun := fun ⟨π, hπ⟩ =>
        ( { toFun := fun ⟨x, hx⟩ => ⟨π x, (hmem_iff π hπ x).mpr hx⟩
            invFun := fun ⟨y, hy⟩ => ⟨π.symm y, (hmem_iff π hπ (π.symm y)).mp (by simpa using hy)⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp },
          { toFun := fun ⟨x, hx⟩ => ⟨π x, fun h => hx ((hmem_iff π hπ x).mp h)⟩
            invFun := fun ⟨y, hy⟩ => ⟨π.symm y, fun h => hy (by simpa using (hmem_iff π hπ (π.symm y)).mpr h)⟩
            left_inv := fun ⟨x, _⟩ => by ext; simp
            right_inv := fun ⟨y, _⟩ => by ext; simp } )
      invFun := fun ⟨f, g⟩ =>
        ⟨ { toFun := fun x => if hx : x ∈ A then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
            invFun := fun y => if hy : y ∈ B then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1
            left_inv := fun x => by
              by_cases hx : x ∈ A
              · simp [hx, (f ⟨x, hx⟩).2]
              · simp [hx, (g ⟨x, hx⟩).2]
            right_inv := fun y => by
              by_cases hy : y ∈ B
              · simp [hy, (f.symm ⟨y, hy⟩).2]
              · simp [hy, (g.symm ⟨y, hy⟩).2] },
          by
            ext y
            simp only [Finset.mem_image, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨x, hx, rfl⟩
              simp [hx, (f ⟨x, hx⟩).2]
            · intro hy
              refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
              simp [(f.symm ⟨y, hy⟩).2] ⟩
      left_inv := fun ⟨π, hπ⟩ => by
        ext x
        by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun ⟨f, g⟩ => by
        ext ⟨x, hx⟩
        · simp [hx]
        · simp [hx] }
  have hcardS : (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => A.image π = B)).card =
      Fintype.card S := (Fintype.card_subtype _).symm
  rw [hcardS, Fintype.card_congr e, Fintype.card_prod]
  have hcA : Fintype.card {x : Fin N // x ∈ A} = a := by simp [Fintype.card_coe, hA]
  have hcB : Fintype.card {y : Fin N // y ∈ B} = a := by simp [Fintype.card_coe, hB]
  have hcAc : Fintype.card {x : Fin N // x ∉ A} = N - a := by
    have h1 : Fintype.card {x : Fin N // x ∈ Aᶜ} = Aᶜ.card := Fintype.card_coe Aᶜ
    have h2 : {x : Fin N // x ∉ A} ≃ {x : Fin N // x ∈ Aᶜ} :=
      Equiv.subtypeEquivRight (fun x => by simp)
    rw [Fintype.card_congr h2, h1, Finset.card_compl, Fintype.card_fin, hA]
  have hcBc : Fintype.card {y : Fin N // y ∉ B} = N - a := by
    have h1 : Fintype.card {y : Fin N // y ∈ Bᶜ} = Bᶜ.card := Fintype.card_coe Bᶜ
    have h2 : {y : Fin N // y ∉ B} ≃ {y : Fin N // y ∈ Bᶜ} :=
      Equiv.subtypeEquivRight (fun y => by simp)
    rw [Fintype.card_congr h2, h1, Finset.card_compl, Fintype.card_fin, hB]
  rw [card_equiv_of_card_eq (by rw [hcA, hcB]), card_equiv_of_card_eq (by rw [hcAc, hcBc]), hcA, hcAc]

/-- Uniform-bijection matching probability: the fraction of permutations `π : Equiv.Perm (Fin N)`
    mapping `A` onto `B` (both of size `a`) is exactly `1 / Nat.choose N a`. -/
theorem prob_perm_image_eq (N a : ℕ) (A B : Finset (Fin N))
    (hA : A.card = a) (hB : B.card = a) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) => A.image π = B)).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = 1 / (Nat.choose N a : ℝ) := by
  have haN : a ≤ N := by
    have h := Finset.card_le_univ A
    rw [hA, Fintype.card_fin] at h
    exact h
  rw [card_perm_image_eq N a A B hA hB, Fintype.card_perm, Fintype.card_fin]
  have hfac : Nat.choose N a * a.factorial * (N - a).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial haN
  have hfacR : (Nat.choose N a : ℝ) * (a.factorial : ℝ) * ((N - a).factorial : ℝ) = (N.factorial : ℝ) := by
    exact_mod_cast hfac
  have hNpos : (N.factorial : ℝ) ≠ 0 := by positivity
  have hchPos : (Nat.choose N a : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos haN)
  rw [Nat.cast_mul, div_eq_div_iff hNpos hchPos]
  linarith

end MathForgeTsp
