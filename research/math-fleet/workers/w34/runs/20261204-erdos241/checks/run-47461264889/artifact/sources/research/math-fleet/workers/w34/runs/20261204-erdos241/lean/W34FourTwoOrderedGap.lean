import W34FourTwoGap
import W34FourTwoOrdered
import W34FourTwoExceptions

/-!
# Unconditional bound for the complete ordered four-positive, two-negative fiber

A proper block contributes at most 48 orderings. Six positive coincidences,
one negative coincidence and eight cross coincidences contribute at most
78 times the squared cardinality in total.
-/

open scoped BigOperators

namespace W34FourTwoOrderedGap

open W34Energy W34Signed W34FourTwoFamily W34FourTwoInterval W34FourTwoPerm
open W34FourTwoOrdered W34FourTwoExceptions W34FourTwoGap

def positivePairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)

def badPos (A : Finset ℕ) (t : ℤ) : Finset Six :=
  positivePairs.biUnion (fun p => repeatPos A t p.1 p.2)

def badNeg (A : Finset ℕ) (t : ℤ) : Finset Six :=
  (fourTwoFiber A t).filter (fun p => p.2.2.1 = p.2.2.2)

def badCross (A : Finset ℕ) (t : ℤ) : Finset Six :=
  (Finset.univ : Finset (Fin 4 × Fin 2)).biUnion (fun p => repeatCross A t p.1 p.2)

theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → Finset β) (n : ℕ) (h : ∀ i ∈ S, (f i).card ≤ n) :
    (S.biUnion f).card ≤ S.card * n := by
  calc
    _ ≤ ∑ i ∈ S, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, n := Finset.sum_le_sum h
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

theorem card_badPos_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    (badPos A t).card ≤ 24 * A.card ^ 2 := by
  calc
    _ ≤ positivePairs.card * (4 * A.card ^ 2) := by
      apply card_biUnion_le_mul
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact (repeatPos_le_first A t hlt.ne).trans (card_first_pos_repeat_le hB3 t)
    _ = _ := by rw [show positivePairs.card = 6 by decide]; ring

theorem card_badCross_le {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    (badCross A t).card ≤ 48 * A.card ^ 2 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin 4 × Fin 2)).card * (6 * A.card ^ 2) := by
      apply card_biUnion_le_mul
      intro p _
      exact (repeatCross_le_first A t p.1 p.2).trans (card_first_cross_le hB3 t)
    _ = _ := by rw [show (Finset.univ : Finset (Fin 4 × Fin 2)).card = 8 by decide]; ring

theorem fiber_subset (A : Finset ℕ) (t : ℤ) :
    fourTwoFiber A t ⊆ ((goodSix A t ∪ badPos A t) ∪ badNeg A t) ∪ badCross A t := by
  intro p hp
  by_cases hP : ∃ i j : Fin 4, i < j ∧ pos p i = pos p j
  · obtain ⟨i,j,hij,h⟩ := hP
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
      Finset.mem_filter.mpr ⟨hp,h⟩⟩
  by_cases hN : neg p 0 = neg p 1
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨hp,hN⟩
  by_cases hX : ∃ (i : Fin 4) (j : Fin 2), pos p i = neg p j
  · obtain ⟨i,j,h⟩ := hX
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp,h⟩⟩
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact mem_goodSix_of_distinct hp (fun i j hij h => hP ⟨i,j,hij,h⟩) hN
    (fun i j h => hX ⟨i,j,h⟩)

theorem fourTwo_le_proper_add_exceptions {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    fourTwo A t ≤ 48 * (blocks A t).card + 78 * A.card ^ 2 := by
  have hc := Finset.card_le_card (fiber_subset A t)
  have h₁ := Finset.card_union_le (goodSix A t) (badPos A t)
  have h₂ := Finset.card_union_le (goodSix A t ∪ badPos A t) (badNeg A t)
  have h₃ := Finset.card_union_le ((goodSix A t ∪ badPos A t) ∪ badNeg A t) (badCross A t)
  have hg := card_goodSix_le A t
  have hp := card_badPos_le hB3 t
  have hn : (badNeg A t).card ≤ 6 * A.card ^ 2 := card_neg_repeat_le hB3 t
  have hx := card_badCross_le hB3 t
  unfold fourTwo
  omega

theorem fourTwo_unconditional_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    (fourTwo A t : ℝ) ≤ (72 / 37 : ℝ) * (A.card : ℝ) ^ 3 + 78 * (A.card : ℝ) ^ 2 := by
  have hc : (fourTwo A t : ℝ) ≤ 48 * ((blocks A t).card : ℝ) + 78 * (A.card : ℝ) ^ 2 := by
    exact_mod_cast fourTwo_le_proper_add_exceptions hB3 t
  linarith [proper_four_two_count_bound hB3 t]

end W34FourTwoOrderedGap
