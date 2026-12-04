import Mathlib

/-!
Exact scalar certificates for the combined mixed and dominant-source
four-set loss. These statements contain no assertion about cube graphs;
the finite counting and asymptotic bridges remain separate obligations.
-/

namespace MathFleet.W33.SourceScalar

theorem source_sos_identity (q : ℝ) :
    q ^ 3 * (4 - 3 * q) / 64 + (q - 2 / 3) ^ 2 / 3 - 55 / 6372 =
      (59 / 192) * (q - 2 / 3 + 8 / 177) ^ 2 +
        (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) *
          (3 * (q - 2 / 3) + 5) / 192 := by
  ring

theorem source_loss_uniform_lower_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    55 / 6372 ≤ q ^ 3 * (4 - 3 * q) / 64 + (q - 2 / 3) ^ 2 / 3 := by
  have hfirst : 0 ≤ (59 / 192 : ℝ) * (q - 2 / 3 + 8 / 177) ^ 2 := by positivity
  have ha : 0 ≤ 1 - 3 * (q - 2 / 3) := by linarith
  have hb : 0 ≤ 3 * (q - 2 / 3) + 5 := by linarith
  have hsecond :
      0 ≤ (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) *
        (3 * (q - 2 / 3) + 5) / 192 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha) hb) (by norm_num)
  have hsum := add_nonneg hfirst hsecond
  rw [← source_sos_identity q] at hsum
  linarith

theorem source_error_polynomial_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ 2 * (24 - 13 * q) ≤ 11 := by
  have hq2 : q ^ 2 ≤ q := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
  have hfactor : 0 ≤ 11 + 11 * q - 13 * q ^ 2 := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hq1) hfactor
  nlinarith

end MathFleet.W33.SourceScalar
#print "FLEET_AUDIT_5e151ce30790cba4913af9ba894573b8"
#print axioms _root_.MathFleet.W33.SourceScalar.source_sos_identity
#print "FLEET_AUDIT_be930172187b7d6bed540e8140e6741e"
#print axioms _root_.MathFleet.W33.SourceScalar.source_loss_uniform_lower_bound
#print "FLEET_AUDIT_c15a6d5cd3ad06af893c93e75466d82a"
#print axioms _root_.MathFleet.W33.SourceScalar.source_error_polynomial_bound
