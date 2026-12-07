prelude
import FleetHelpers.TwoActiveArithmetic

namespace FleetHelpers.ActiveFrontierArithmetic
open FleetHelpers.TwoActiveArithmetic

/-- The fifth active colour receiving from both opposite active colours has bounded weight. -/
theorem receiving_both_weight (t r s e epsilon w z x y : Int)
    (residual_bound : epsilon < t)
    (left_mass : t < x) (right_mass : t < y)
    (left_cover : x + s - w ≤ 2 * t)
    (right_cover : y + r + e ≤ 2 * t)
    (moment : t * (x + y) - x * y ≤ z)
    (cycle_bound : z ≤ t * (r + s) - r * s + e * (epsilon - s))
    (outgoing_bound : w ≤ t - epsilon) : 2 * e + r ≤ t := by
  have lower := rectangle_lower t x y (r + e) (s - w) z
    left_mass right_mass (by omega) (by omega) moment
  have product := Int.mul_nonneg (show 0 ≤ t - epsilon - w by omega)
    (show 0 ≤ t - r - e by omega)
  by_cases bound : 2 * e + r ≤ t
  · exact bound
  · have strict := Int.mul_pos (show 0 < t - epsilon by omega)
      (show 0 < 2 * e + r - t by omega)
    rw [show 2 * e = e + e by omega] at strict
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add] at lower cycle_bound product strict
    simp only [Int.mul_comm] at lower cycle_bound product strict
    omega

/-- Active scaling bounds missing faces crossing between active and inactive colours. -/
theorem active_scaling_bound (second first outgoing coefficient m1 m2 m3 : Int)
    (stationary : 3 * second - 6 * first + coefficient * (m1 + 2 * m2 + 3 * m3) = 0)
    (curvature : 0 ≤ 6 * outgoing - 12 * first + coefficient * (2 * m2 + 6 * m3)) :
    3 * second + coefficient * (m1 + m2) ≤ 3 * outgoing := by
  have rearrange (u v : Int) : coefficient * (u * v) = u * (coefficient * v) := by
    rw [← Int.mul_assoc, Int.mul_comm coefficient u, Int.mul_assoc]
  simp only [Int.mul_add, rearrange] at stationary curvature ⊢
  omega

#print axioms receiving_both_weight
#print axioms active_scaling_bound
end FleetHelpers.ActiveFrontierArithmetic
