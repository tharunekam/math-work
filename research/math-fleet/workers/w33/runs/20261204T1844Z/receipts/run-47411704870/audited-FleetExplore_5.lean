import Mathlib

/-!
Exact scalar certificates for the joint cycle/cut loss calculation.
These prove the polynomial inequalities only; the graph-counting and
asymptotic bridges remain independent obligations.
-/

namespace MathFleet.W33.JointScalar

theorem low_sos_identity (q : ℝ) :
    q ^ 3 * (16 - 11 * q) / 256 + (q - 2 / 3) ^ 2 / 3 - 8849 / 960336 =
      (247 / 768) * (q - 2 / 3 + 112 / 2223) ^ 2 +
        (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) *
          (11 * (q - 2 / 3) + 17) / 768 := by
  ring

theorem low_uniform_lower_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    8849 / 960336 ≤ q ^ 3 * (16 - 11 * q) / 256 + (q - 2 / 3) ^ 2 / 3 := by
  have hfirst : 0 ≤ (247 / 768 : ℝ) * (q - 2 / 3 + 112 / 2223) ^ 2 := by
    positivity
  have ha : 0 ≤ 1 - 3 * (q - 2 / 3) := by linarith
  have hb : 0 ≤ 11 * (q - 2 / 3) + 17 := by linarith
  have hsecond :
      0 ≤ (q - 2 / 3) ^ 2 * (1 - 3 * (q - 2 / 3)) *
        (11 * (q - 2 / 3) + 17) / 768 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ha) hb) (by norm_num)
  have hsum := add_nonneg hfirst hsecond
  rw [← low_sos_identity q] at hsum
  linarith

theorem high_identity (q : ℝ) :
    (-9 * q ^ 4 + 14 * q ^ 3 - 4 * q ^ 2) / 64 - 9 / 625 =
      (5 * q - 4) * (49 + (1 - q) * (1125 * q ^ 2 + 275 * q + 95)) / 40000 := by
  ring

theorem high_lower_bound (q : ℝ) (hq0 : 4 / 5 ≤ q) (hq1 : q ≤ 1) :
    9 / 625 ≤ (-9 * q ^ 4 + 14 * q ^ 3 - 4 * q ^ 2) / 64 := by
  have hq : 0 ≤ q := by linarith
  have ha : 0 ≤ 5 * q - 4 := by linarith
  have hb : 0 ≤ 1 - q := by linarith
  have hc : 0 ≤ 1125 * q ^ 2 + 275 * q + 95 := by positivity
  have hd : 0 ≤ 49 + (1 - q) * (1125 * q ^ 2 + 275 * q + 95) := by
    nlinarith [mul_nonneg hb hc]
  have hprod := div_nonneg (mul_nonneg ha hd) (by norm_num : (0 : ℝ) ≤ 40000)
  rw [← high_identity q] at hprod
  linarith

noncomputable def jointPolynomial (q : ℝ) : ℝ :=
  if q ≤ 4 / 5 then q ^ 3 * (16 - 11 * q) / 256
  else (-9 * q ^ 4 + 14 * q ^ 3 - 4 * q ^ 2) / 64

theorem joint_uniform_lower_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    8849 / 960336 ≤ jointPolynomial q + (q - 2 / 3) ^ 2 / 3 := by
  by_cases hbranch : q ≤ 4 / 5
  · simpa only [jointPolynomial, if_pos hbranch] using low_uniform_lower_bound q hq0 hq1
  · have hq : 4 / 5 ≤ q := by linarith
    have hhigh := high_lower_bound q hq hq1
    simp only [jointPolynomial, if_neg hbranch]
    nlinarith [sq_nonneg (q - 2 / 3)]

theorem low_error_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 4 / 5) :
    q ^ 2 * (96 - 49 * q) / 256 ≤ 11 / 64 := by
  have hqone : q ≤ 1 := by linarith
  have hq2 : q ^ 2 ≤ q := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqone)]
  have ha : 0 ≤ 4 - 5 * q := by linarith
  have hb : 0 ≤ 1136 + 1420 * q - 1225 * q ^ 2 := by nlinarith
  have hprod := mul_nonneg ha hb
  nlinarith

theorem high_error_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (-21 * q ^ 3 + 36 * q ^ 2 - 4 * q) / 64 ≤ 11 / 64 := by
  have hq2 : q ^ 2 ≤ q := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
  have hb : 0 ≤ 11 + 15 * q - 21 * q ^ 2 := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hq1) hb
  nlinarith

end MathFleet.W33.JointScalar
#print "FLEET_AUDIT_4b24917df48263f38150e085315659d1"
#print axioms _root_.MathFleet.W33.JointScalar.low_sos_identity
#print "FLEET_AUDIT_fcc2aa97b5c2b49bf7509025e92f0cf1"
#print axioms _root_.MathFleet.W33.JointScalar.low_uniform_lower_bound
#print "FLEET_AUDIT_7e9a1bb8ffc6e296001a1ce2926ee72c"
#print axioms _root_.MathFleet.W33.JointScalar.high_identity
#print "FLEET_AUDIT_afe48575cc8add83d6bfa95d1a0a4a04"
#print axioms _root_.MathFleet.W33.JointScalar.high_lower_bound
#print "FLEET_AUDIT_7cdb049553af4d1be8f25d08e5c3489f"
#print axioms _root_.MathFleet.W33.JointScalar.joint_uniform_lower_bound
#print "FLEET_AUDIT_86e8322c132dfaf7e51fa94e1941f44e"
#print axioms _root_.MathFleet.W33.JointScalar.low_error_bound
#print "FLEET_AUDIT_e8a073ac1ff0b19225fe0c2e232f711c"
#print axioms _root_.MathFleet.W33.JointScalar.high_error_bound
