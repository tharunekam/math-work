import Mathlib

namespace Erdos132.OddPolygonExtension

/-- Once the double radii have been sorted opposite to the polygon's chord
classes, the largest class forces b>1 while the next chord gap forces b<1. -/
theorem incompatible_top_and_gap {b c1 c2 s2 s3 : ℝ}
    (bnonneg : 0 ≤ b) (cpos : 0 ≤ c2) (cgap : c2 < c1)
    (spos : 0 < s3) (sgap : s2 < s3)
    (top : 1+b^2+2*b*c2=2+2*c1) (gap : b*s3=s2) : False := by
  have ble : b < 1 := by
    by_contra! opposite
    nlinarith [mul_nonneg (sub_nonneg.mpr opposite) spos.le]
  have bsquare : b^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ble.le) (by linarith : 0≤1+b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ble.le) cpos]

#print axioms incompatible_top_and_gap

end Erdos132.OddPolygonExtension
