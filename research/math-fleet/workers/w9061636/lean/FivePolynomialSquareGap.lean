import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open Polynomial

namespace BealCM.RealCorrespondence

/-- Four vanishing coefficients of the square of a degree-six polynomial
force its degree-three coefficient to vanish as well. -/
theorem square_degree_six_coefficient_gap
    {K : Type*} [Field K] [CharZero K]
    (q : K[X]) (degree : q.natDegree = 6)
    (zero0 : (q ^ 2).coeff 0 = 0)
    (zero11 : (q ^ 2).coeff 11 = 0)
    (zero10 : (q ^ 2).coeff 10 = 0)
    (zero8 : (q ^ 2).coeff 8 = 0) :
    (q ^ 2).coeff 3 = 0 := by
  have nonzero : q ≠ 0 := by
    intro zero
    simp [zero] at degree
  have leading : q.coeff 6 ≠ 0 := by
    rw [← degree]
    exact leadingCoeff_ne_zero.mpr nonzero
  have above (n : ℕ) (bound : 6 < n) : q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have twice_leading : (2 : K) * q.coeff 6 ≠ 0 :=
    mul_ne_zero (by norm_num) leading
  have coefficient0 : q.coeff 0 = 0 := by
    have product : q.coeff 0 * q.coeff 0 = 0 := by
      simpa only [pow_two, mul_coeff_zero] using zero0
    exact (mul_eq_zero.mp product).elim id id
  have coefficient5 : q.coeff 5 = 0 := by
    have product : (2 : K) * q.coeff 6 * q.coeff 5 = 0 := by
      rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map] at zero11
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at zero11
      change (∑ i ∈ Finset.range 12, q.coeff i * q.coeff (11 - i)) = 0 at zero11
      norm_num [Finset.sum_range_succ, above] at zero11
      linear_combination zero11
    exact (mul_eq_zero.mp product).resolve_left twice_leading
  have coefficient4 : q.coeff 4 = 0 := by
    have product : (2 : K) * q.coeff 6 * q.coeff 4 = 0 := by
      rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map] at zero10
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at zero10
      change (∑ i ∈ Finset.range 11, q.coeff i * q.coeff (10 - i)) = 0 at zero10
      norm_num [Finset.sum_range_succ, above, coefficient5] at zero10
      linear_combination zero10
    exact (mul_eq_zero.mp product).resolve_left twice_leading
  have coefficient2 : q.coeff 2 = 0 := by
    have product : (2 : K) * q.coeff 6 * q.coeff 2 = 0 := by
      rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map] at zero8
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at zero8
      change (∑ i ∈ Finset.range 9, q.coeff i * q.coeff (8 - i)) = 0 at zero8
      norm_num [Finset.sum_range_succ, above, coefficient5, coefficient4] at zero8
      linear_combination zero8
    exact (mul_eq_zero.mp product).resolve_left twice_leading
  rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  change (∑ i ∈ Finset.range 4, q.coeff i * q.coeff (3 - i)) = 0
  norm_num [Finset.sum_range_succ, coefficient0, coefficient2]

#print axioms square_degree_six_coefficient_gap

end BealCM.RealCorrespondence
