import Mathlib

namespace Erdos132.TwoSidedSpokes

/-- Edge counts for the common core and the two disjoint sets of hidden spokes. -/
theorem four_spokes_count (s z a b l u v h k : ℕ)
    (left : a + l ≤ 2) (right : b + l ≤ 2)
    (mixedLeft : a + l + u ≤ 3) (mixedRight : b + l + v ≤ 3)
    (atU : k + u ≤ 2) (atC : h + v ≤ 2)
    (coreLeft : 2*z + b + k ≤ 2*s)
    (coreRight : 2*z + a + h ≤ 2*s) :
    z + a + b + l + u + v + h + k ≤ s + 6 := by
  omega

/-- Two separated levels of horizontal spread bound the diameter of the common lens.
    The hypotheses use centimetres when the second-largest distance is a metre. -/
theorem common_lens_square (s x y : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 40)
    (hx : 0 ≤ x) (hsx : x ≤ s) (hy : 0 ≤ y) (hsy : y ≤ 57 - s/2) :
    x^2 + y^2 ≤ 57^2 := by
  have xprod := mul_nonneg (sub_nonneg.mpr hsx) (by linarith : 0 ≤ s+x)
  have yprod := mul_nonneg (sub_nonneg.mpr hsy) (by linarith : 0 ≤ 57-s/2+y)
  have sprod := mul_nonneg hs (by linarith : 0 ≤ 40-s)
  nlinarith

end Erdos132.TwoSidedSpokes
