import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos132.IntegerObstruction

open scoped BigOperators

/-- An integer linear combination divisible entrywise by seven can obstruct a proposed
residue vector, regardless of the valuation of seven in the characteristic-zero ring. -/
theorem no_integral_realization
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (red : R →+* ZMod 7) {n m : ℕ}
    (M : Fin m → Fin n → ℤ) (w : Fin m → ℤ) (c : Fin n → ℤ)
    (z : Fin n → ZMod 7)
    (certificate : ∀ j, ∑ i, w i * M i j = 7 * c j)
    (nonzero : (∑ j, (c j : ZMod 7) * z j) ≠ 0)
    (X : Fin n → R) (reduces : ∀ j, red (X j) = z j)
    (equations : ∀ i, ∑ j, (M i j : R) * X j = 0) : False := by
  have lifted (j : Fin n) : ∑ i, (w i : R) * (M i j : R) = 7 * (c j : R) := by
    exact_mod_cast certificate j
  have zero : (7 : R) * ∑ j, (c j : R) * X j = 0 := calc
    (7 : R) * ∑ j, (c j : R) * X j =
        ∑ j, (7 * (c j : R)) * X j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, (∑ i, (w i : R) * (M i j : R)) * X j := by
      simp_rw [lifted]
    _ = ∑ i, (w i : R) * ∑ j, (M i j : R) * X j := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [equations]
  have cX : (∑ j, (c j : R) * X j) = 0 :=
    (mul_eq_zero.mp zero).resolve_left (by norm_num)
  apply nonzero
  simpa [map_sum, map_mul, reduces] using congrArg red cX

end Erdos132.IntegerObstruction

#print axioms Erdos132.IntegerObstruction.no_integral_realization
