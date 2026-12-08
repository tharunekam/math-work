import W160Mask
import RobustHalf

namespace W160PairNeighborhood
open W160VegaRounding
open scoped BigOperators

/-- Two reference halves may lose different amounts of mass under the new capacity.
The sum of the deficits suffices because either resulting half can be chosen. -/
theorem sparse_of_combined_deficit (u v w : V → ℝ)
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (hw : ∀ z, 0 ≤ w z)
    (huSum : (∑ z, u z) = 1/2) (hvSum : (∑ z, v z) = 1/2) (hn : (∑ z, w z) = 1)
    (keep : (1/2 - ∑ z, min (u z) (w z)) + (1/2 - ∑ z, min (v z) (w z)) ≤
      2/25 - (energy u + energy v)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ z ∈ I, w z) ≤ 1/2 ∧
      1/2 - (∑ z ∈ I, w z) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  obtain ⟨s, hs, hsm, hse⟩ := W160RobustHalf.of_deficit adj w u hw hu hn huSum
    (energy u) (1/2 - ∑ z, min (u z) (w z)) le_rfl le_rfl
  obtain ⟨t, ht, htm, hte⟩ := W160RobustHalf.of_deficit adj w v hw hv hn hvSum
    (energy v) (1/2 - ∑ z, min (v z) (w z)) le_rfl le_rfl
  change energy s ≤ _ at hse
  change energy t ≤ _ at hte
  by_cases sparse : 25 * energy s ≤ 1
  · exact mask_of_half w s hs hsm sparse
  · apply mask_of_half w t ht htm
    linarith [lt_of_not_ge sparse]

private theorem combined_loss (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * ((a - min a c) + (b - min b c)) ≤ |a + b - c| + (a + b - c) := by
  by_cases h1 : a ≤ c <;> by_cases h2 : b ≤ c
  · rw [min_eq_left h1, min_eq_left h2]
    linarith [neg_abs_le (a + b - c)]
  · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
    linarith [le_abs_self (a + b - c)]
  · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
    linarith [le_abs_self (a + b - c)]
  · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
    linarith [le_abs_self (a + b - c)]

/-- Transfer a cheap complementary pair from its center to an L¹ neighborhood. -/
theorem sparse_of_pair_l1 (u v w : V → ℝ)
    (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z) (hw : ∀ z, 0 ≤ w z)
    (huSum : (∑ z, u z) = 1/2) (hvSum : (∑ z, v z) = 1/2) (hn : (∑ z, w z) = 1)
    (ball : (∑ z, |u z + v z - w z|) ≤ 2 * (2/25 - (energy u + energy v))) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ z ∈ I, w z) ≤ 1/2 ∧
      1/2 - (∑ z ∈ I, w z) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  apply sparse_of_combined_deficit u v w hu hv hw huSum hvSum hn
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun z _ => combined_loss (u z) (v z) (w z) (hu z) (hv z) (hw z))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    huSum, hvSum, hn] at h
  linarith only [h, ball]

end W160PairNeighborhood
