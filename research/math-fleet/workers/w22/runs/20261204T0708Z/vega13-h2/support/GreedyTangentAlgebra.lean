import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! A linear sufficient condition for the greedy weighted sparse-half cost. -/
namespace W22Vega13

/-- Homogeneous exact tangent: the integer-parameter expression is a
supporting halfspace for the greedy energy margin on a nonnegative first side.
Only k>0 is necessary; d may be any real number. -/
theorem greedy_tangent_cap (S u a k d : ℝ) (hk : 0 < k) (ha : 0 ≤ a)
    (ht : 0 ≤ 50*k^2*u + (50*k^2-d^2)*a + (2*k*d-25*k^2)*S) :
    25*a*(S-2*u-2*a) ≤ S^2 := by
  have identity : k^2 * (S^2-25*a*(S-2*u-2*a)) =
      (k*S-d*a)^2 + a*(50*k^2*u+(50*k^2-d^2)*a+(2*k*d-25*k^2)*S) := by ring
  have hn := add_nonneg (sq_nonneg (k*S-d*a)) (mul_nonneg ha ht)
  rw [← identity] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos hk)).mp hn)

#print axioms greedy_tangent_cap
end W22Vega13
