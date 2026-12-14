import Mathlib

namespace W57.OlerDeficit

theorem face_slack (areaTerm m k : ℝ)
    (h : 2*k+m ≤ areaTerm+k+1) : 0 ≤ areaTerm-(m+k-1) := by
  linarith

theorem global_slack (n r hullTerm diskTerm deficit : ℝ)
    (hcount : n = 1+r+hullTerm-deficit) (hlower : diskTerm ≤ n)
    (harea : hullTerm ≤ diskTerm) : deficit ≤ r+1 := by
  linarith

theorem sorted_offset_charge (r q t : ℝ)
    (hr : 0 < r) (ht : 0 ≤ t) (htr : t ≤ r) :
    (q*r+t)^2 ≤ r*(q*r+t)+2*r*(r*q*(q-1)/2+q*t) := by
  have hprod := mul_nonneg ht (sub_nonneg.mpr htr)
  nlinarith

theorem large_face_ratio (k K : ℝ)
    (hk : 1 ≤ k) (hK : K+1 ≤ k) :
    (K+1)*(k-1) ≤ k*(k-1) := by
  exact mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hk)

theorem matching_mobile (m s touching : ℝ)
    (ht : touching ≤ s) : m-s ≤ m-touching := by
  linarith

end W57.OlerDeficit
