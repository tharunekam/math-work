import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Exact optimized gap for any fixed positive shift perturbation. -/
theorem fixed_gap_factor (u d w : ℤ) :
    let t := 2*u*(u-1)+2*d
    let s := 1+t+t*(t-u)-(d-1)*(u-1)
    let Q := t*(t+1)+t*w^2+(2*(s-1)-2*t^2-3*t)*w
    2*Q-(t-2*w)*(t-2*w+2) =
      4*d^2+2*(t-2)*(w-u)*(w-u+1)-4*(d+1)*(u-1)*(w-u) := by
  dsimp
  ring

theorem fixed_gap_scalar_nonneg (t C j : ℤ) (ht : 2 ≤ t)
    (hC : 0 ≤ C) (hmax : C ≤ 2*(t-2)) :
    0 ≤ (t-2)*j*(j+1)-C*j := by
  by_cases hj : j ≤ 0
  · have hprod : 0 ≤ j*(j+1) := by
      by_cases hzero : j = 0
      · simp [hzero]
      · exact mul_nonneg_of_nonpos_of_nonpos hj (by omega)
    have h1 := mul_nonneg (show 0 ≤ t-2 by omega) hprod
    have h2 := mul_nonpos_of_nonneg_of_nonpos hC hj
    nlinarith only [h1,h2]
  · have h1 := mul_nonneg (show 0 ≤ t-2 by omega) (show 0 ≤ j-1 by omega)
    have h2 : 0 ≤ (t-2)*(j+1)-C := by nlinarith only [h1,hmax]
    have h3 := mul_nonneg (show 0 ≤ j by omega) h2
    nlinarith only [h3]

/-- Summing the symmetric weighted rows fixes the vacancy total. -/
theorem fixed_gap_moment_cancel (u d : ℤ) :
    let r := u^2-2*u+d
    let t := 2*r+2*u
    let b := 2*r+u
    let F := -(d-1)*(u-1)
    let K := r-(d-1)*u+2*d-1
    (b-u+1)*F+2*r*(r+1)+2*d^2-t*K+u*(t-2) = 2*r+F := by
  dsimp
  ring

theorem fixed_gap_negative_defect (x : ℤ) :
    2*max (-x) 0 ≤ x*(x-1) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (show -x ≤ 0 by omega)]
    by_cases hz : x = 0
    · simp [hz]
    · have h := mul_nonneg hx (show 0 ≤ x-1 by omega)
      nlinarith only [h]
  · rw [max_eq_left (show 0 ≤ -x by omega)]
    have h := mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x-1 by omega)
    nlinarith only [h]

theorem fixed_gap_positive_square_defect (x : ℤ) :
    (max x 0)^2 ≤ max x 0+x*(x-1) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    nlinarith only []
  · rw [max_eq_right (show x ≤ 0 by omega)]
    have h := mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) (show x-1 ≤ 0 by omega)
    nlinarith only [h]

/-- Integer row multiplicity forces a diagonal second-moment lower bound. -/
theorem fixed_gap_diagonal_lower (u r k n diag : ℤ) (hu : 1 ≤ u)
    (hn : u ≤ n) (hd : n^2+r+u+k-n ≤ diag) :
    u^2+r+k ≤ diag := by
  have h := mul_nonneg (show 0 ≤ n-u by omega) (show 0 ≤ n+u-1 by omega)
  nlinarith only [h,hd]

/-- The weighted second-order vacancy row has this exact lower bound. -/
theorem fixed_gap_second_order_lower (r u k K n diag v S : ℤ)
    (hu : 0 ≤ u) (hrk : 0 ≤ r-k) (hn : u ≤ n)
    (hd : u^2+r+k ≤ diag)
    (hv : v = K*(r+u+k)+u*(K+u*(-r+k)-(r+u+k-n)))
    (hs : S = v+(r-k)*diag) :
    K*(r+2*u+k)-u*(r+k)+r^2-k^2 ≤ S := by
  have h1 := mul_nonneg hu (show 0 ≤ n-u by omega)
  have h2 := mul_nonneg hrk (show 0 ≤ diag-(u^2+r+k) by omega)
  nlinarith only [h1,h2,hv,hs]

/-- Negative weights may be discarded in a nonnegative second-order row. -/
theorem fixed_gap_signed_upper {ι : Type*} (s : Finset ι)
    (f p : ι → ℤ) (a : ℤ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hc : ∀ i ∈ s, p i ≤ a+f i) :
    (∑ i ∈ s, f i*p i) ≤
      a*(∑ i ∈ s, max (f i) 0)+(∑ i ∈ s, (max (f i) 0)^2) := by
  calc
    _ ≤ ∑ i ∈ s, (a*max (f i) 0+(max (f i) 0)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hf : 0 ≤ f i
      · rw [max_eq_left hf]
        have h := mul_le_mul_of_nonneg_left (hc i hi) hf
        nlinarith only [h]
      · rw [max_eq_right (show f i ≤ 0 by omega)]
        have h := mul_nonpos_of_nonpos_of_nonneg (show f i ≤ 0 by omega) (hp i hi)
        simpa using h
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]

/-- Exact comparison expansion, before any asymptotic simplification. -/
theorem fixed_gap_comparison_expand (r u d k : ℤ) :
    let K := r-(d-1)*u+2*d-1
    let F := -(d-1)*(u-1)
    K*(r+2*u+k)-u*(r+k)+r^2-k^2-
      ((r+k+1)*(2*r+F+d^2)+2*d^2) =
    r*(u-d^2+d-k-2)-d^2*k-3*d^2+d*k-2*d*u^2+
      5*d*u-d-k^2-k*u+2*u^2-3*u+1 := by
  dsimp
  ring

/-- Finite strict lower/upper discrepancy. Its hypotheses hold for all
sufficiently large u with r=u^2-2u+d and fixed positive d. -/
theorem fixed_gap_comparison_positive (r u d k : ℤ)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hr : 0 < r)
    (hru : u ≤ r) (hrsq : u^2 ≤ 2*r)
    (hrconst : d^3+5*d^2+d ≤ r)
    (hlarge : d^2+5*d+6 < u)
    (hklo : -d ≤ k) (hkhi : k ≤ d) :
    let K := r-(d-1)*u+2*d-1
    let F := -(d-1)*(u-1)
    (r+k+1)*(2*r+F+d^2)+2*d^2 <
      K*(r+2*u+k)-u*(r+k)+r^2-k^2 := by
  dsimp
  have hcoef := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ d-k by omega)
  have hk1 := mul_nonneg (sq_nonneg d) (show 0 ≤ d-k by omega)
  have hk2 := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d+k by omega)
  have hk3 := mul_nonneg (show 0 ≤ d-k by omega) (show 0 ≤ d+k by omega)
  have hk4 := mul_nonneg hu (show 0 ≤ d-k by omega)
  have hdu2 := mul_nonneg (show 0 ≤ 2*d by omega) (show 0 ≤ 2*r-u^2 by omega)
  have hdu := mul_nonneg (show 0 ≤ d+3 by omega) (show 0 ≤ r-u by omega)
  have hpos := mul_pos hr (show 0 < u-d^2-5*d-6 by omega)
  have h5du := mul_nonneg (show 0 ≤ 5*d by omega) hu
  nlinarith only [hcoef,hk1,hk2,hk3,hk4,hdu2,hdu,hpos,h5du,sq_nonneg u,hrconst]

end Erdos552

#print axioms Erdos552.fixed_gap_factor
#print axioms Erdos552.fixed_gap_scalar_nonneg
#print axioms Erdos552.fixed_gap_moment_cancel
#print axioms Erdos552.fixed_gap_negative_defect
#print axioms Erdos552.fixed_gap_positive_square_defect
#print axioms Erdos552.fixed_gap_diagonal_lower
#print axioms Erdos552.fixed_gap_second_order_lower
#print axioms Erdos552.fixed_gap_signed_upper
#print axioms Erdos552.fixed_gap_comparison_expand
#print axioms Erdos552.fixed_gap_comparison_positive
