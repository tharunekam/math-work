import Mathlib

/-!
Exact algebraic certificate for the mixed-four-set path-loss calculation.
This proves the scalar inequality only. Its use in an arbitrary cube graph
still requires the separately written counting and recurrence argument.
-/

namespace MathFleet.W33.MixedScalar

theorem mixed_sos_identity (q : ℝ) :
    q ^ 3 * (1 - q) / 16 + (q - 2 / 3) ^ 2 / 3 - 71 / 11664 =
      (q - 2 / 3 + 1 / 54) ^ 2 / 4 +
        (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) * (q - 2 / 3 + 2) / 48 := by
  ring

theorem mixed_loss_uniform_lower_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    71 / 11664 ≤ q ^ 3 * (1 - q) / 16 + (q - 2 / 3) ^ 2 / 3 := by
  have hfirst : 0 ≤ (q - 2 / 3 + 1 / 54) ^ 2 / 4 := by positivity
  have ha : 0 ≤ 1 - 3 * (q - 2 / 3) := by linarith
  have hb : 0 ≤ q - 2 / 3 + 2 := by linarith
  have hsecond :
      0 ≤ (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) * (q - 2 / 3 + 2) / 48 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha) hb) (by norm_num)
  have hsum := add_nonneg hfirst hsecond
  rw [← mixed_sos_identity q] at hsum
  linarith

end MathFleet.W33.MixedScalar
#print "FLEET_AUDIT_94fc77f9f62ee65d3aefcb591dfd3361"
#print axioms _root_.MathFleet.W33.MixedScalar.mixed_sos_identity
#print "FLEET_AUDIT_36d06315060eea08fb80aadfc337a3fc"
#print axioms _root_.MathFleet.W33.MixedScalar.mixed_loss_uniform_lower_bound
