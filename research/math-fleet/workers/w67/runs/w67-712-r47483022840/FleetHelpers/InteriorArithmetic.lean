prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.InteriorArithmetic

private theorem square_nonnegative (z : Int) : 0 ≤ z * z := by
  by_cases positive : 0 ≤ z
  · exact Int.mul_nonneg positive positive
  · have negative : 0 ≤ -z := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      using Int.mul_nonneg negative negative

/-- Euler stationarity identifies the objective with twice the first residual moment. -/
theorem stationary_objective (t first second missing : Int)
    (stationary : 9 * second - 6 * (t * first) + 18 * missing = 0) :
    3 * second + 6 * missing = 2 * (t * first) := by
  omega

theorem first_moment_bound (t first second missing : Int)
    (positive : 0 < t)
    (stationary : 9 * second - 6 * (t * first) + 18 * missing = 0)
    (violation : 3 * second + 6 * missing < t * (t * t)) :
    2 * first < t * t := by
  have value := stationary_objective t first second missing stationary
  by_cases bound : 2 * first < t * t
  · exact bound
  · have product := Int.mul_nonneg (show 0 ≤ t by omega)
      (show 0 ≤ 2 * first - t * t by omega)
    rw [Int.mul_sub, ← Int.mul_assoc t 2 first, Int.mul_comm t 2,
      Int.mul_assoc] at product
    omega

/-- The first residual moment forces both part masses away from the threshold. -/
theorem product_gap (t a b first : Int)
    (residual : t * (a + b) - a * b ≤ first)
    (small : 2 * first < t * t) :
    t * t < 2 * ((a - t) * (b - t)) := by
  simp only [Int.mul_add] at residual
  simp only [Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm a t]
  omega

theorem part_masses (t a b : Int)
    (mass : 2 * t < a + b)
    (gap : t * t < 2 * ((a - t) * (b - t))) :
    t < a ∧ t < b := by
  have square : 0 ≤ t * t := square_nonnegative t
  have left : t < a := by
    by_cases bound : t < a
    · exact bound
    · have product := Int.mul_nonneg (show 0 ≤ t - a by omega)
        (show 0 ≤ b - t by omega)
      simp only [Int.sub_mul, Int.mul_sub] at product gap
      omega
  have right : t < b := by
    by_cases bound : t < b
    · exact bound
    · have product := Int.mul_nonneg (show 0 ≤ a - t by omega)
        (show 0 ≤ t - b by omega)
      simp only [Int.sub_mul, Int.mul_sub] at product gap
      omega
  exact ⟨left, right⟩

/-- The total mass exceeds the quadratic form of the 2+sqrt(2) threshold. -/
theorem total_mass_square (t a b : Int)
    (gap : t * t < 2 * ((a - t) * (b - t))) :
    2 * (t * t) < (a + b - 2 * t) * (a + b - 2 * t) := by
  have square := square_nonnegative (a - b)
  rw [show 2 * t = t + t by omega]
  simp only [Int.sub_mul, Int.mul_sub] at square gap
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  simp only [Int.mul_comm b a, Int.mul_comm t a, Int.mul_comm t b] at square gap ⊢
  omega

#print axioms stationary_objective
#print axioms first_moment_bound
#print axioms product_gap
#print axioms part_masses
#print axioms total_mass_square
end FleetHelpers.InteriorArithmetic
