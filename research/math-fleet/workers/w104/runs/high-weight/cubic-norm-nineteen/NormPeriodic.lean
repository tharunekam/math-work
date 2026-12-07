import Mathlib

namespace MathFleet.W104.NormPeriodic
open scoped BigOperators

/-- Abstract periodic geometric sum; finite-field transport is separate. -/
theorem periodic_norm_sum {R : Type*} [CommSemiring R] (x : R)
    (t b : ℕ) (hx : x ^ t = 1) :
    (∑ i ∈ Finset.range (t * b), x ^ i) =
      b • (∑ i ∈ Finset.range t, x ^ i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : (∑ i ∈ Finset.range t, x ^ (t * b + i)) =
        (∑ i ∈ Finset.range t, x ^ i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add, pow_mul, hx, one_pow, one_mul]
    rw [hs]
    simp [Nat.succ_eq_add_one, add_nsmul]

theorem periodic_norm_blocks {R : Type*} [CommSemiring R] (x : R)
    (t b : ℕ) (hx : x ^ t = 1) :
    (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range t, x ^ (t * i + j)) =
      b • (∑ j ∈ Finset.range t, x ^ j) := by
  calc
    _ = ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range t, x ^ j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_add, pow_mul, hx, one_pow, one_mul]
    _ = _ := by simp

#print axioms periodic_norm_sum
#print axioms periodic_norm_blocks

end MathFleet.W104.NormPeriodic
