import Mathlib

namespace Erdos552

theorem reflection_quartic_center (h t v w : ℝ) :
    (t^2-h^2)^2+(6*t^2-2*h^2)*v+w =
    (t^2-h^2+3*v)^2+4*h^2*v+w-9*v^2 := by ring

theorem reflection_quartic_even (h t v w : ℝ) (hw : 0 ≤ w) :
    4*h^2*v-9*v^2 ≤ (t^2-h^2)^2+(6*t^2-2*h^2)*v+w := by
  rw [reflection_quartic_center]
  nlinarith only [sq_nonneg (t^2-h^2+3*v),hw]

theorem reflection_quartic_odd (h t v w m M : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 2*h) (hM : 0 ≤ M)
    (hm : -M ≤ m) (hw : 0 ≤ w) :
    4*h^2*v-9*v^2-8*h*M ≤ (t^2-h^2)^2+(6*t^2-2*h^2)*v+w+4*t*m := by
  rw [reflection_quartic_center]
  have h1 := mul_le_mul_of_nonneg_left hm ht
  have h2 := mul_le_mul_of_nonneg_right ht' hM
  nlinarith only [h1,h2,hw,sq_nonneg (t^2-h^2+3*v)]

theorem reflection_quartic_long (k : ℝ) (hk : 15 ≤ k) :
    4*k+2/3 ≤ k*(k^2-4)/48 := by
  have hk2 : 225 ≤ k^2 := by nlinarith [sq_nonneg (k-15)]
  have h1 := mul_nonneg (show 0 ≤ k-15 by linarith) (show 0 ≤ k^2-196 by linarith)
  nlinarith only [h1,hk2]

theorem reflection_quartic_discard (d : ℝ) (hd : 17 ≤ d) :
    15*d ≤ (d-1)^2 := by
  nlinarith [sq_nonneg (d-17)]

theorem reflection_quartic_graph_budget (s t q a b e err : ℝ)
    (he : e ≤ 3/2-2*a+err) (ha : 0 ≤ a)
    (h : 4-4*s-6*t+b ≤ e+err)
    (hs : s ≤ q) (ht : t ≤ q) :
    1/4+a/5+b/10-err/5 ≤ q := by
  linarith only [he,h,hs,ht]

end Erdos552

#print axioms Erdos552.reflection_quartic_center
#print axioms Erdos552.reflection_quartic_even
#print axioms Erdos552.reflection_quartic_odd
#print axioms Erdos552.reflection_quartic_long
#print axioms Erdos552.reflection_quartic_discard
#print axioms Erdos552.reflection_quartic_graph_budget
