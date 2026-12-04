import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.RelativePeriods
import FleetResearch.W23.A401119.DescentPolynomial
import Mathlib

/-! Binary factor tests for arbitrary relative degree. -/

namespace MathFleet.W23.A401119

open Polynomial

def binaryPairCenterFixedPolynomial (e : ℕ) : (ZMod 2)[X] :=
  (X ^ 2 + X) ^ (2 ^ (e * 2)) - (X ^ 2 + X)

theorem relative_gcd_dvd_coordinate_and_center {n e d : ℕ} (hn : n ≠ 0)
    (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4) :
    EuclideanDomain.gcd (binaryFieldPolynomial n) (binaryDerivativeFixedPolynomial e d)
      ∣ binaryFieldPolynomial (e * 4) ∧
    EuclideanDomain.gcd (binaryFieldPolynomial n) (binaryDerivativeFixedPolynomial e d)
      ∣ binaryPairCenterFixedPolynomial e := by
  have hp (x : GaloisField 2 n)
      (hx : (binaryDerivativeFixedPolynomial e d).eval₂
        (algebraMap (ZMod 2) (GaloisField 2 n)) x = 0) :
      x ^ (2 ^ (e * 4)) = x ∧ (x ^ 2 + x) ^ (2 ^ (e * 2)) = x ^ 2 + x := by
    have hb : ((x + 1) ^ d + x ^ d) ^ (2 ^ e) = (x + 1) ^ d + x ^ d := by
      simpa [binaryDerivativeFixedPolynomial, binaryDerivativePolynomial, sub_eq_zero] using hx
    exact normalized_relative_periods hdu _ x hb rfl
  constructor
  · apply (binary_field_gcd_dvd_iff hn _ _).mpr
    intro x hx
    simpa [binaryFieldPolynomial, sub_eq_zero] using (hp x hx).1
  · apply (binary_field_gcd_dvd_iff hn _ _).mpr
    intro x hx
    simpa [binaryPairCenterFixedPolynomial, sub_eq_zero] using (hp x hx).2

theorem diffUnif_gt_four_of_relative_binary_factor {n e d : ℕ} (hn : n ≠ 0)
    (f : (ZMod 2)[X]) (ha : f ∣ binaryFieldPolynomial n)
    (hb : f ∣ binaryDerivativeFixedPolynomial e d)
    (hbad : (¬ f ∣ binaryFieldPolynomial (e * 4)) ∨
      ¬ f ∣ binaryPairCenterFixedPolynomial e) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  have hc := relative_gcd_dvd_coordinate_and_center (e := e) hn (Nat.le_of_not_gt h)
  have hg := EuclideanDomain.dvd_gcd ha hb
  exact hbad.elim (fun h1 => h1 (hg.trans hc.1)) (fun h2 => h2 (hg.trans hc.2))

end MathFleet.W23.A401119
