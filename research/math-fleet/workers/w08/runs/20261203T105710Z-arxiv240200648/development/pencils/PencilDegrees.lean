import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def gramOfPolynomial (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ) - 1) * P.derivative ^ 2 - C (n : ℂ) * P * P.derivative.derivative

noncomputable def sparseBase (k : ℕ) : ℂ[X] := X ^ (k + 4) + X ^ (k + 2)

theorem natDegree_sparseBase (k : ℕ) : (sparseBase k).natDegree = k + 4 := by
  unfold sparseBase
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simp only [natDegree_X_pow]
  omega

theorem monic_sparseBase (k : ℕ) : (sparseBase k).Monic := by
  unfold sparseBase
  apply Polynomial.Monic.add_of_left (monic_X_pow _)
  simp only [degree_X_pow]
  exact_mod_cast (by omega : k + 2 < k + 4)

set_option maxHeartbeats 1400000 in
theorem gram_sparseBase (k : ℕ) :
    gramOfPolynomial (k + 4) (sparseBase k) =
      C (-2 * ((k : ℂ) + 4)) * X ^ (2*k+4) +
      C (2 * ((k : ℂ) + 2)) * X ^ (2*k+2) := by
  unfold gramOfPolynomial sparseBase
  simp only [map_add, derivative_X_pow, derivative_C_mul, Nat.cast_add, Nat.cast_ofNat,
    show k + 4 - 1 = k + 3 by omega,
    show k + 3 - 1 = k + 2 by omega,
    show k + 2 - 1 = k + 1 by omega,
    show k + 1 - 1 = k by omega,
    show 2 * k = k + k by omega,
    pow_add, map_sub, map_mul, map_neg, map_ofNat, map_natCast, pow_one]
  ring

theorem natDegree_gram_sparseBase (k : ℕ) :
    (gramOfPolynomial (k + 4) (sparseBase k)).natDegree = 2*k + 4 := by
  rw [gram_sparseBase]
  have ha : -2 * ((k : ℂ) + 4) ≠ 0 := by
    norm_num
    exact_mod_cast (by omega : k + 4 ≠ 0)
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_mul_le ..)
  simp only [natDegree_C, natDegree_X_pow, zero_add]
  omega

end MobiusAlignment
