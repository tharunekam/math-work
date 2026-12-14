import Mathlib

namespace W57.IntegratedDeficit

theorem large_face_charge (k : ℝ) (hk : 4 ≤ k) :
    k*(k-1)/2 ≤ (k-1)*(k-2) := by
  have h : 0 ≤ (k-1)*(k-4) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h]

theorem aggregate_vertex_charge (s r L T E : ℝ)
    (hs : s = 1+r+r*(r-1)/2-L) (hT : T ≤ 2*L+E) :
    s ≤ 1+r+r*(r-1)/2-(T-E)/2 := by
  linarith

theorem divisible_vertex_bound (s r : ℝ) (hr : 0 ≤ r)
    (h : s ≤ 1+r+r*(r-1)/2-(r*(r/3)-r/3)/2) :
    s ≤ r^2/3+5*r/6+1 := by
  nlinarith only [h, hr]

theorem nondivisible_vertex_bound (s r q : ℝ) (hr : 0 ≤ r)
    (hq : (r-2)/3 ≤ q)
    (h : s ≤ 1+r+r*(r-1)/2-r*q/2) :
    s ≤ r^2/3+5*r/6+1 := by
  have hm : 0 ≤ r*(q-(r-2)/3) := mul_nonneg hr (sub_nonneg.mpr hq)
  nlinarith only [hm,h]

theorem population_deficit (n s r D p c : ℝ)
    (hr : 0 ≤ r) (hR : r ≤ p*D/2)
    (hn : c*D^2 ≤ n) (hs : s ≤ r^2/3+5*r/6+1) :
    (c-p^2/12)*D^2-5*p*D/12-1 ≤ n-s := by
  have hm : 0 ≤ (p*D/2-r)*(p*D/2+r) :=
    mul_nonneg (sub_nonneg.mpr hR) (add_nonneg (hr.trans hR) hr)
  nlinarith only [hm, hR, hn, hs]

end W57.IntegratedDeficit
