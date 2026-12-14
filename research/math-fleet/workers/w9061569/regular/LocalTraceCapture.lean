import Mathlib

namespace Erdos552

theorem local_trace_affine_identity (x θ u : ℝ) :
    (1-u*θ*x)^2 =
      (1+u)^2-2*u*(1+u)*(1+θ*x)+u^2*(1+θ*x)^2 := by
  ring

theorem local_trace_ellipse_identity (τ m R J H : ℝ) :
    (H*τ^2-4*J*τ*m+4*R*m^2)*R =
      (R*H-J^2)*τ^2+(2*R*m-J*τ)^2 := by
  ring

theorem local_trace_ellipse_debit (τ m R J H E : ℝ)
    (hR : 0 < R) (hD : 0 < R*H-J^2)
    (he : H*τ^2-4*J*τ*m+4*R*m^2 ≤ E*(R*H-J^2)) :
    τ^2/R+(2*R*m-J*τ)^2/(R*(R*H-J^2)) ≤ E := by
  have hp : 0 < R*(R*H-J^2) := mul_pos hR hD
  have h : (R*H-J^2)*τ^2+(2*R*m-J*τ)^2 ≤ E*(R*(R*H-J^2)) := by
    rw [← local_trace_ellipse_identity]
    calc
      _ ≤ (E*(R*H-J^2))*R := mul_le_mul_of_nonneg_right he hR.le
      _ = _ := by ring
  calc
    _ = ((R*H-J^2)*τ^2+(2*R*m-J*τ)^2)/(R*(R*H-J^2)) := by
      field_simp [ne_of_gt hR, ne_of_gt hD]
    _ ≤ E := (div_le_iff₀ hp).2 h

theorem local_trace_product_budget (τ m k E D E0 D0 m0 cap : ℝ)
    (h : (τ-2*k*m)^2 ≤ E*D)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hE0 : E ≤ E0) (hD0 : D ≤ D0)
    (hk : 0 ≤ k) (hm : m ≤ m0)
    (hc : 2*k*m0 < cap)
    (hstrict : E0*D0 < (cap-2*k*m0)^2) :
    τ < cap := by
  have hprod : E*D ≤ E0*D0 :=
    (mul_le_mul_of_nonneg_right hE0 hD).trans
      (mul_le_mul_of_nonneg_left hD0 (hE.trans hE0))
  have hkm : 2*k*m ≤ 2*k*m0 :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  by_contra! hn
  have hgap : 0 ≤ (τ-2*k*m)-(cap-2*k*m0) := by linarith
  have hsum : 0 ≤ (τ-2*k*m)+(cap-2*k*m0) := by linarith
  nlinarith [mul_nonneg hgap hsum]

theorem local_trace_near_49 (τ m E D : ℝ)
    (h : (τ-2*(3/4)*m)^2 ≤ E*D)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hE0 : E ≤ 59/100) (hD0 : D ≤ 5437001/24343200)
    (hm : m ≤ 1/200) :
    τ < 371/1000 := by
  apply local_trace_product_budget τ m (3/4) E D (59/100)
    (5437001/24343200) (1/200) (371/1000) h hE hD hE0 hD0
  · norm_num
  · exact hm
  · norm_num
  · norm_num

theorem local_trace_near_499 (τ m E D : ℝ)
    (h : (τ-2*(4/5)*m)^2 ≤ E*D)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hE0 : E ≤ 529/1000) (hD0 : D ≤ 43060959317/241271662500)
    (hm : m ≤ 1/2000) :
    τ < 309/1000 := by
  apply local_trace_product_budget τ m (4/5) E D (529/1000)
    (43060959317/241271662500) (1/2000) (309/1000) h hE hD hE0 hD0
  · norm_num
  · exact hm
  · norm_num
  · norm_num

theorem local_trace_near_4999 (τ m E D : ℝ)
    (h : (τ-2*(5/6)*m)^2 ≤ E*D)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hE0 : E ≤ 1273/2500) (hD0 : D ≤ 43827093961/257960295000)
    (hm : m ≤ 1/20000) :
    τ < 295/1000 := by
  apply local_trace_product_budget τ m (5/6) E D (1273/2500)
    (43827093961/257960295000) (1/20000) (295/1000) h hE hD hE0 hD0
  · norm_num
  · exact hm
  · norm_num
  · norm_num

theorem local_trace_variance_algebra (τ M : ℝ) :
    (4*M-3*τ^2+τ^2)/2 = τ^2+2*(M-τ^2) := by ring

end Erdos552

#print axioms Erdos552.local_trace_affine_identity
#print axioms Erdos552.local_trace_ellipse_identity
#print axioms Erdos552.local_trace_ellipse_debit
#print axioms Erdos552.local_trace_product_budget
#print axioms Erdos552.local_trace_near_49
#print axioms Erdos552.local_trace_near_499
#print axioms Erdos552.local_trace_near_4999
#print axioms Erdos552.local_trace_variance_algebra
