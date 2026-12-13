import Mathlib

namespace Erdos552

theorem covariance_visibility_commute {R : Type*} [Ring R] (B D : R)
    (hL : (1-B)*D*B=0) (hR : B*D*(1-B)=0) : D*B=B*D := by
  have hl : D*B-B*D*B=0 := by
    calc
      D*B-B*D*B = (1-B)*D*B := by noncomm_ring
      _ = 0 := hL
  have hr : B*D-B*D*B=0 := by
    calc
      B*D-B*D*B = B*D*(1-B) := by noncomm_ring
      _ = 0 := hR
  exact (sub_eq_zero.mp hl).trans (sub_eq_zero.mp hr).symm

theorem covariance_visibility_idempotent {R : Type*} [Ring R] (B D E : R)
    (hL : (1-B)*D*B=0) (hR : B*D*(1-B)=0) (hDE : D*E=1) :
    B*B=B := by
  have hc := covariance_visibility_commute B D hL hR
  have hr : B*D*B = B*D := by
    apply Eq.symm
    apply sub_eq_zero.mp
    calc
      B*D-B*D*B = B*D*(1-B) := by noncomm_ring
      _ = 0 := hR
  calc
    B*B = (B*B)*(D*E) := by rw [hDE, mul_one]
    _ = B*(B*D)*E := by noncomm_ring
    _ = B*(D*B)*E := by rw [hc]
    _ = (B*D*B)*E := by noncomm_ring
    _ = (B*D)*E := by rw [hr]
    _ = B := by rw [mul_assoc,hDE,mul_one]

theorem covariance_visibility_tail_bound (x y C : ℝ)
    (hC : 0 ≤ C) (hy : |y| ≤ C) (hx : 2*C < |x|) :
    x^2 ≤ 4*(x-y)^2 := by
  have htriangle : |x| ≤ |x-y| + |y| := by
    calc
      |x| = |(x-y)+y| := by ring_nf
      _ ≤ |x-y|+|y| := abs_add_le _ _
  have ha : |x| ≤ 2*|x-y| := by linarith
  have hb : 0 ≤ (2*|x-y|-|x|)*(2*|x-y|+|x|) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith [sq_abs x, sq_abs (x-y)]

theorem covariance_visibility_three_negative (x y z w : ℝ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (hw : w ≤ 1)
    (hxx : x^2=5/4) (hyy : y^2=5/4) (hzz : z^2=5/4) :
    x+y+z+w < -3/2 := by
  have h : ∀ t : ℝ, t ≤ 1 → t^2=5/4 → t < -1 := by
    intro t ht ht2
    by_contra! hh
    have := mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)
    nlinarith
  linarith [h x hx hxx, h y hy hyy, h z hz hzz]

theorem covariance_visibility_simplex_card (r m beta : ℝ)
    (hb : 0 < beta) (hm : 0 < m)
    (h : 0 ≤ beta*m*(r+1-m)) : m ≤ r+1 := by
  by_contra! hn
  have hneg : beta*m*(r+1-m) < 0 := mul_neg_of_pos_of_neg
    (mul_pos hb hm) (by linarith)
  linarith

theorem covariance_visibility_simplex_weight (r beta p : ℝ)
    (hb : 0 < beta) (hr : 0 ≤ r)
    (h : 0 = p*r*beta-(1-p)*beta) : p = 1/(r+1) := by
  have h' : beta*(p*(r+1)-1)=0 := by linarith [h]
  have hp : p*(r+1)-1=0 := (mul_eq_zero.mp h').resolve_left (ne_of_gt hb)
  apply (eq_div_iff (show r+1 ≠ 0 by linarith)).2
  linarith

theorem covariance_visibility_simplex_energy (beta trS trS2 : ℝ)
    (h : trS2=beta*trS) : 2*beta*trS-2*trS2=0 := by
  rw [h]
  ring

end Erdos552

#print axioms Erdos552.covariance_visibility_commute
#print axioms Erdos552.covariance_visibility_idempotent
#print axioms Erdos552.covariance_visibility_tail_bound
#print axioms Erdos552.covariance_visibility_three_negative
#print axioms Erdos552.covariance_visibility_simplex_card
#print axioms Erdos552.covariance_visibility_simplex_weight
#print axioms Erdos552.covariance_visibility_simplex_energy
