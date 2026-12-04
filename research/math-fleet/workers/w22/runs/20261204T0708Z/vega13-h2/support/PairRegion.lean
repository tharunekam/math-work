import Mathlib

/-!
# An exact polynomial region for the claimed Vega13 H2 problem

Coordinates: 0..4 are p0..p4 and 5..12 are t0..t7.  For the endpoint
F = {2,3,5,7,8,10,11}, j = 12, put u = x2+x3, a = x5, b = x7,
c = x8, d = x10, e = x11, and S = sum x.  The displayed polynomial
is exactly Q of that fractional endpoint.  The graph identification and
endpoint feasibility are separate obligations; this lemma does not prove H2.
-/

namespace MathFleet.Vega13.Geometry

theorem pair_region_polynomial
    (S u a b c d e : ℝ)
    (hS : 0 ≤ S) (hu : 11 * S ≤ 50 * u) (huUpper : 2 * u ≤ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    25 * (2 * (a * d + a * e + b * c + b * e) +
      (S - 2 * (u + a + b + c + d + e)) * (c + d + e)) ≤
        (49 / 50 : ℝ) * S ^ 2 := by
  have hleft : 0 ≤ 50 * u - 11 * S := by linarith
  have hright : 0 ≤ 39 * S - 50 * u := by linarith
  have hprod : 0 ≤ (50 * u - 11 * S) * (39 * S - 50 * u) :=
    mul_nonneg hleft hright
  have hac : 0 ≤ a * c := mul_nonneg ha hc
  have hbd : 0 ≤ b * d := mul_nonneg hb hd
  have hsq := sq_nonneg (4 * (c + d + e) - S + 2 * u)
  have identity :
      (49 / 50 : ℝ) * S ^ 2 -
        25 * (2 * (a * d + a * e + b * c + b * e) +
          (S - 2 * (u + a + b + c + d + e)) * (c + d + e)) =
      (1 / 200 : ℝ) * ((50 * u - 11 * S) * (39 * S - 50 * u)) +
        (25 / 8 : ℝ) * (4 * (c + d + e) - S + 2 * u) ^ 2 +
        50 * (a * c) + 50 * (b * d) := by ring
  have rhs_nonnegative : 0 ≤
      (1 / 200 : ℝ) * ((50 * u - 11 * S) * (39 * S - 50 * u)) +
        (25 / 8 : ℝ) * (4 * (c + d + e) - S + 2 * u) ^ 2 +
        50 * (a * c) + 50 * (b * d) := by positivity
  linarith

#print axioms pair_region_polynomial

end MathFleet.Vega13.Geometry
