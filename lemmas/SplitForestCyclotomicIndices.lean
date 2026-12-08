import Mathlib.Data.Nat.Totient

/-!
# The degrees and indices of the extra cyclotomic factors

When d is odd the additional divisors of 2d are precisely twice the divisors
of d. Thus the number of sectors is the divisor count and their degrees sum to d.
-/

namespace Erdos1052.SplitForestDyadic

open scoped BigOperators

/-- The degrees contributed by passing from d to 2d sum exactly to d. -/
theorem extraDegrees {d : Nat} (pos : 0 < d) :
    (∑ j ∈ (2 * d).divisors \ d.divisors, j.totient) = d := by
  have sub := Nat.divisors_subset_of_dvd (by omega : 2 * d ≠ 0) (Nat.dvd_mul_left d 2)
  have eq := Finset.sum_sdiff (f := Nat.totient) sub
  rw [Nat.sum_totient, Nat.sum_totient] at eq
  omega

/-- The extra indices are doubled odd divisors, with no repetition. -/
theorem extraDivisorsOdd {d : Nat} (odd : Odd d) :
    (2 * d).divisors \ d.divisors = d.divisors.image (fun j => 2 * j) := by
  obtain ⟨t, ht⟩ := odd
  have dn : d ≠ 0 := by omega
  have evenD : ¬ 2 ∣ d := by omega
  ext x
  simp only [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨div, _⟩, outside⟩
    have evenX : 2 ∣ x := by
      by_contra h
      have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
      exact outside ⟨cop.dvd_of_dvd_mul_left div, dn⟩
    obtain ⟨j, rfl⟩ := evenX
    exact ⟨j, ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) div, dn⟩, rfl⟩
  · rintro ⟨j, ⟨div, _⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left _ div, by omega⟩,
      fun h => evenD (Nat.dvd_trans (Nat.dvd_mul_right 2 j) h.1)⟩

theorem extraCount {d : Nat} (odd : Odd d) :
    ((2 * d).divisors \ d.divisors).card = d.divisors.card := by
  rw [extraDivisorsOdd odd]
  exact Finset.card_image_of_injective _ (by
    intro x y h
    change 2 * x = 2 * y at h
    omega)

/-- The degree hypothesis in the coefficient theorem holds for each actual sector. -/
theorem extraDegreeBound {d j : Nat} (odd : Odd d) (index : j ∈ (2 * d).divisors \ d.divisors) :
    1 < j ∧ j.totient ≤ d := by
  rw [extraDivisorsOdd odd] at index
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp index
  have tp := Nat.pos_of_mem_divisors ht
  have dt := Nat.dvd_of_mem_divisors ht
  obtain ⟨k, dk⟩ := odd
  have no2 : ¬ 2 ∣ t := fun h => (by omega : ¬ 2 ∣ d) (Nat.dvd_trans h dt)
  have oddT : Odd t := ⟨t / 2, by omega⟩
  exact ⟨by omega, (Nat.totient_two_mul_of_odd oddT).le.trans
    ((Nat.totient_le t).trans (Nat.divisor_le ht))⟩

end Erdos1052.SplitForestDyadic
