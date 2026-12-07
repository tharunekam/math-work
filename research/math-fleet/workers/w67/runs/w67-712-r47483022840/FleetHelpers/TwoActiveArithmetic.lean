prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.TwoActiveArithmetic

/-- Bounds from the two active outgoing covers preserve the product inequality. -/
theorem rectangle_lower (t x y r s z : Int)
    (left_mass : t < x) (right_mass : t < y)
    (left_cover : x + s ≤ 2 * t) (right_cover : y + r ≤ 2 * t)
    (moment : t * (x + y) - x * y ≤ z) :
    t * (r + s) - r * s ≤ z := by
  have first := Int.mul_nonneg (show 0 ≤ 2 * t - x - s by omega)
    (show 0 ≤ y - t by omega)
  have second := Int.mul_nonneg (show 0 ≤ 2 * t - y - r by omega)
    (show 0 ≤ t - s by omega)
  rw [show 2 * t = t + t by omega] at first second
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at first second moment ⊢
  simp only [Int.mul_comm] at first second moment ⊢
  omega

private theorem zero_left_of_nonpositive_product (x y : Int)
    (nonnegative : 0 ≤ x) (positive : 0 < y) (product : x * y ≤ 0) : x = 0 := by
  by_cases zero : x = 0
  · exact zero
  · have strict := Int.mul_pos (show 0 < x by omega) positive
    omega

/-- The four cycle inequalities are all tight when the two cover bounds apply. -/
theorem four_edges_tight (t a b c d alpha beta gamma delta : Int)
    (positive_alpha : 0 < alpha) (positive_beta : 0 < beta)
    (positive_gamma : 0 < gamma) (positive_delta : 0 < delta)
    (edge_a : a + delta ≤ t) (edge_b : b + alpha ≤ t)
    (edge_c : c + beta ≤ t) (edge_d : d + gamma ≤ t)
    (lower : t * ((alpha + gamma) + (beta + delta))
      - (alpha + gamma) * (beta + delta)
      ≤ a * alpha + b * beta + c * gamma + d * delta) :
    a + delta = t ∧ b + alpha = t ∧ c + beta = t ∧ d + gamma = t := by
  have gap_a : 0 ≤ t - delta - a := by omega
  have gap_b : 0 ≤ t - alpha - b := by omega
  have gap_c : 0 ≤ t - beta - c := by omega
  have gap_d : 0 ≤ t - gamma - d := by omega
  have product_a := Int.mul_nonneg gap_a (show 0 ≤ alpha by omega)
  have product_b := Int.mul_nonneg gap_b (show 0 ≤ beta by omega)
  have product_c := Int.mul_nonneg gap_c (show 0 ≤ gamma by omega)
  have product_d := Int.mul_nonneg gap_d (show 0 ≤ delta by omega)
  have sum_nonpositive :
      (t - delta - a) * alpha + (t - alpha - b) * beta
      + (t - beta - c) * gamma + (t - gamma - d) * delta ≤ 0 := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add] at lower ⊢
    simp only [Int.mul_comm] at lower ⊢
    omega
  have zero_a := zero_left_of_nonpositive_product (t - delta - a) alpha
    gap_a positive_alpha (by omega)
  have zero_b := zero_left_of_nonpositive_product (t - alpha - b) beta
    gap_b positive_beta (by omega)
  have zero_c := zero_left_of_nonpositive_product (t - beta - c) gamma
    gap_c positive_gamma (by omega)
  have zero_d := zero_left_of_nonpositive_product (t - gamma - d) delta
    gap_d positive_delta (by omega)
  omega

/-- Any missing directed path conflicts with stationarity on the remaining square. -/
theorem missing_path_conflict (t a b c coefficient : Int)
    (nonnegative_a : 0 ≤ a) (positive_b : 0 < b)
    (part_mass : t < a + c) (coefficient_bound : 6 ≤ coefficient)
    (stationary_bound : coefficient * (a * b) ≤ 6 * (b * (t - c))) : False := by
  have ab := Int.mul_nonneg nonnegative_a (show 0 ≤ b by omega)
  have excess := Int.mul_nonneg (show 0 ≤ coefficient - 6 by omega) ab
  have strict := Int.mul_pos positive_b (show 0 < a + c - t by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add] at excess strict stationary_bound
  simp only [Int.mul_comm] at excess strict stationary_bound
  omega

#print axioms rectangle_lower
#print axioms four_edges_tight
#print axioms missing_path_conflict
end FleetHelpers.TwoActiveArithmetic
