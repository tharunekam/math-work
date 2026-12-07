import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open scoped BigOperators

variable {X : Type*} [DecidableEq X]

/-- Count pairs (x,t) with x in both the chosen vertex support and the face. -/
theorem sum_incidence (s : Finset X) (R : Finset (Finset X)) :
    (∑ x ∈ s, (R.filter fun t => x ∈ t).card) = ∑ t ∈ R, (t ∩ s).card := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ t ∈ R, if x ∈ t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ t ∈ R, ∑ x ∈ s, if x ∈ t then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      have eq : s.filter (fun x => x ∈ t) = t ∩ s := by ext x; simp [and_comm]
      rw [← eq, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The set of possible active neighbours contributed by faces containing x. -/
def near (s : Finset X) (R : Finset (Finset X)) (x : X) : Finset X :=
  (R.filter fun t => x ∈ t).biUnion fun t => (t ∩ s).erase x

theorem near_bound (s : Finset X) (R : Finset (Finset X)) {x : X} (hx : x ∈ s) (k : ℕ)
    (arity : ∀ t ∈ R, (t ∩ s).card ≤ k+1) :
    (near s R x).card ≤ (R.filter fun t => x ∈ t).card * k := by
  classical
  calc
    _ ≤ ∑ t ∈ R.filter (fun t => x ∈ t), ((t ∩ s).erase x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ R.filter (fun t => x ∈ t), k := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hr, xt⟩ := Finset.mem_filter.mp ht
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨xt, hx⟩)]
      have := arity t hr
      omega
    _ = _ := by simp

/-- A critical shadow on at most five triangles either has at most three
active labels, or all its relevant faces together use at most nine labels. -/
theorem five_face_count (s : Finset X) (R : Finset (Finset X)) (few : R.card ≤ 5)
    (arity : ∀ t ∈ R, t.card = 3) (relevant : ∀ t ∈ R, 2 ≤ (t ∩ s).card)
    (minimum : ∀ x ∈ s, 3 ≤ (near s R x).card) :
    s.card ≤ 3 ∨ (R.biUnion id).card ≤ 9 := by
  classical
  let inside := ∑ t ∈ R, (t ∩ s).card
  let outside := ∑ t ∈ R, (t \ s).card
  have maxIn (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (arity t ht)
  have total : inside + outside = R.card * 3 := by
    dsimp only [inside, outside]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ R, 3 := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (Finset.card_inter_add_card_sdiff t s).trans (arity t ht)
      _ = _ := by simp
  by_cases full : ∃ t ∈ R, (t ∩ s).card = 3
  · right
    have two (x : X) (hx : x ∈ s) : 2 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 2 maxIn
      have deg := minimum x hx
      omega
    have double : s.card * 2 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 2 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum two
        _ = _ := sum_incidence s R
    obtain ⟨t, ht, whole⟩ := full
    have under : outside < R.card := by
      have strict : (∑ u ∈ R, (u \ s).card) < ∑ _ ∈ R, 1 := by
        apply Finset.sum_lt_sum
        · intro u hu
          have eq := Finset.card_inter_add_card_sdiff u s
          have aa := arity u hu
          have rr := relevant u hu
          omega
        · refine ⟨t, ht, ?_⟩
          have eq := Finset.card_inter_add_card_sdiff t s
          have aa := arity t ht
          omega
      change (∑ u ∈ R, (u \ s).card) < R.card
      simpa using strict
    have subset : R.biUnion id ⊆ s ∪ R.biUnion (fun t => t \ s) := by
      intro x hx
      obtain ⟨t, ht, xt⟩ := Finset.mem_biUnion.mp hx
      by_cases xs : x ∈ s
      · exact Finset.mem_union_left _ xs
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_sdiff.mpr ⟨xt, xs⟩⟩)
    have bound : (R.biUnion id).card ≤ s.card + outside :=
      (Finset.card_le_card subset).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    omega
  · left
    have maxTwo (t : Finset X) (ht : t ∈ R) : (t ∩ s).card ≤ 2 := by
      have lim := maxIn t ht
      have ne : (t ∩ s).card ≠ 3 := fun h => full ⟨t, ht, h⟩
      omega
    have three (x : X) (hx : x ∈ s) : 3 ≤ (R.filter fun t => x ∈ t).card := by
      have lim := near_bound s R hx 1 maxTwo
      have deg := minimum x hx
      omega
    have triple : s.card * 3 ≤ inside := by
      calc
        _ = ∑ _ ∈ s, 3 := by simp
        _ ≤ ∑ x ∈ s, (R.filter fun t => x ∈ t).card := Finset.sum_le_sum three
        _ = _ := sum_incidence s R
    have cap : inside ≤ R.card * 2 := by
      calc
        _ ≤ ∑ _ ∈ R, 2 := Finset.sum_le_sum maxTwo
        _ = _ := by simp
    omega

end W868.FiveFace

#print axioms W868.FiveFace.sum_incidence
#print axioms W868.FiveFace.near_bound
#print axioms W868.FiveFace.five_face_count
