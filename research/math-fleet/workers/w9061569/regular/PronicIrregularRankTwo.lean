import Mathlib

namespace Erdos552

theorem pronic_irregular_rank_two_fourth (d u H : ℝ) (hu : u^2=u) :
    (d+u)^2+(d-1)*(d+u)+H=2*d^2-d+3*d*u+H := by
  nlinarith

theorem pronic_irregular_rank_two_diagonal (d u H q a : ℝ) :
    (2*d^2-d+3*d*u+H)+(2-2*a)*q+
      (a^2-3*a-2*d+1)*(d+u)-a^2*d+a*d+d^2 =
    d^2-2*a*d-2*(a-1)*q+(d+a^2-3*a+1)*u+H := by
  ring

theorem pronic_irregular_rank_two_projected_mean (N m d : ℝ) :
    N*(d+1)*m-m*(N*d+m)=m*(N-m) := by
  ring

theorem pronic_irregular_rank_two_projected_center (d u H alpha : ℝ) :
    d*(u-alpha)+(H-alpha*(d+u)-alpha*(1-alpha)) =
    d*u+H-2*d*alpha-alpha*u-alpha*(1-alpha) := by
  ring

theorem pronic_irregular_rank_two_principal_cancel (C d u H alpha : ℝ) :
    C+4*d*alpha+2*(d*u+H-2*d*alpha)=C+2*d*u+2*H := by
  ring

theorem pronic_irregular_rank_two_high_budget (d eta H q t : ℝ)
    (he : eta ≤ 1) (hH : 0 ≤ H) (hq : 0 ≤ q) (ht : 1 ≤ t) :
    d/2+eta-d-H+(1-t)*q-1 ≤ -d/2 := by
  nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) hq]

theorem pronic_irregular_rank_two_high_residue (d eta H q a : ℝ)
    (he : eta ≤ 1) (hH : 0 ≤ H) (hq : 0 ≤ q) (ha : 1 ≤ a) :
    d/2+eta-a^2-1/4-2*(a-1)*q+(-d+a^2-3*a+1)-H ≤ -d/2 := by
  nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) hq]

end Erdos552

#print axioms Erdos552.pronic_irregular_rank_two_fourth
#print axioms Erdos552.pronic_irregular_rank_two_diagonal
#print axioms Erdos552.pronic_irregular_rank_two_projected_mean
#print axioms Erdos552.pronic_irregular_rank_two_projected_center
#print axioms Erdos552.pronic_irregular_rank_two_principal_cancel
#print axioms Erdos552.pronic_irregular_rank_two_high_budget
#print axioms Erdos552.pronic_irregular_rank_two_high_residue
