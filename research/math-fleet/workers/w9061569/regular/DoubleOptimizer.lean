import Mathlib

namespace Erdos552

theorem double_optimizer_tie (r : ℤ) :
    2*r*(2*r-r+1)=2*(r+1)*(2*r-(r+1)+1) := by ring

theorem double_optimizer_intersection (r f : ℤ)
    (h₀ : (f+r-1)*(f+r)=0) (h₁ : (f+r)*(f+r+1)=0) :
    f = -r := by
  rcases mul_eq_zero.mp h₀ with h | h
  · rcases mul_eq_zero.mp h₁ with h' | h' <;> omega
  · omega

theorem double_optimizer_T_row (r u K n l0 l1 : ℤ)
    (hd : n+l0+l1=r+u) (hr : -r*n+l1=K-u*r) :
    l1=K+r*(n-u) ∧ l0=r-K-(r+1)*(n-u) := by
  constructor <;> nlinarith only [hd,hr]

theorem double_optimizer_high_row (r K m : ℤ)
    (hr : 0 < r) (hk : r < K) (hk' : K < 2*r)
    (h0 : 0 ≤ r-K-(r+1)*m) (h1 : 0 ≤ K+r*m) : m = -1 := by
  have hm0 : m ≤ -1 := by
    by_contra hh
    have h := mul_nonneg (show 0 ≤ r+1 by omega) (show 0 ≤ m by omega)
    nlinarith only [hk,h0,h]
  have hm1 : -1 ≤ m := by
    by_contra hh
    have h := mul_le_mul_of_nonneg_left (show m ≤ -2 by omega) (show 0 ≤ r by omega)
    nlinarith only [hk',h1,h]
  omega

theorem double_optimizer_mid_row (r K m : ℤ)
    (hr : 0 < r) (hk : 0 ≤ K) (hk' : K < r)
    (h0 : 0 ≤ r-K-(r+1)*m) (h1 : 0 ≤ K+r*m) : m = 0 := by
  have hm0 : m ≤ 0 := by
    by_contra hh
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ r+1 by omega)
    nlinarith only [hk,h0,h]
  have hm1 : 0 ≤ m := by
    by_contra hh
    have h := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show 0 ≤ r by omega)
    nlinarith only [hk',h1,h]
  omega

theorem double_optimizer_low_row (r K m : ℤ)
    (hr : 0 < r) (hk : -r < K) (hk' : K < 0)
    (h0 : 0 ≤ r-K-(r+1)*m) (h1 : 0 ≤ K+r*m) : m = 1 := by
  have hm0 : m ≤ 1 := by
    by_contra hh
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) (show 0 ≤ r+1 by omega)
    nlinarith only [hk,h0,h]
  have hm1 : 1 ≤ m := by
    by_contra hh
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by omega) (show m ≤ 0 by omega)
    nlinarith only [hk',h1,h]
  omega

theorem double_optimizer_zero_row_max (r u K n : ℤ)
    (hr : 0 ≤ r) (hk : 2*u-3 < K)
    (h : 0 ≤ 2*r+2*u-1-K-(r+1)*n) : n ≤ 1 := by
  by_contra hh
  have h' := mul_le_mul_of_nonneg_left (show 2 ≤ n by omega) (show 0 ≤ r+1 by omega)
  nlinarith only [hk,h,h']

theorem double_optimizer_zero_row_min (r u K n : ℤ)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hk : K < 0)
    (h : 0 ≤ K-u+r*n) : 1 ≤ n := by
  by_contra hh
  have h' := mul_nonpos_of_nonneg_of_nonpos hr (show n ≤ 0 by omega)
  nlinarith only [hu,hk,h,h']

theorem double_optimizer_param_formulas (u j h : ℤ) :
    let D := u*(u-1)+j
    let t := 2*D
    let s := 4*D*D+D-(u*(u-1)*(u-1)+2*j*(u-1)+h)-(D-1)*u
    let F := s-1-t-t*(t-u)
    let K := s-t*t-1+u*(t-u)
    F=u-1-(u-1)*j-h ∧ K=u*u-u-1-(u-3)*j-h ∧ D-u=u*u-2*u+j := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem double_optimizer_K_range (u j h : ℤ)
    (hu : 4 ≤ u) (hj0 : 2 ≤ j) (hj1 : j ≤ 2*u-2)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 4*u-7) :
    let r := u*u-2*u+j
    let K := u*u-u-1-(u-3)*j-h
    (-r < K ∧ K < r) := by
  have h0 := mul_le_mul_of_nonneg_left hj0 (show 0 ≤ u-2 by omega)
  have h1 := mul_le_mul_of_nonpos_left hj1 (show 4-u ≤ 0 by omega)
  dsimp
  constructor
  · nlinarith only [h1,hh1,hu]
  · nlinarith only [h0,hh0,hu]

theorem double_optimizer_K_positive (u j h : ℤ)
    (hu : 4 ≤ u) (hj : j ≤ u-2) (hh : h ≤ u-3) :
    3*u-4 ≤ u*u-u-1-(u-3)*j-h := by
  have h0 := mul_le_mul_of_nonneg_left hj (show 0 ≤ u-3 by omega)
  nlinarith only [h0,hh]

theorem double_optimizer_K_negative (u j h : ℤ)
    (hu : 4 ≤ u) (hj : u+2 ≤ j) (hh : u+4 ≤ h) :
    u*u-u-1-(u-3)*j-h ≤ 1-u := by
  have h0 := mul_le_mul_of_nonneg_left hj (show 0 ≤ u-3 by omega)
  nlinarith only [h0,hh]

theorem double_optimizer_mid_gap (u j h : ℤ)
    (hu : 9 ≤ u) (hj : 4 ≤ j) (hh : 1 ≤ h) :
    0 < h+j*(u-3)-3*u+3 := by
  have h0 := mul_le_mul_of_nonneg_left hj (show 0 ≤ u-3 by omega)
  nlinarith only [h0,hu,hh]

theorem double_optimizer_low_gap (u j h : ℤ)
    (hu : 5 ≤ u) (hj : j ≤ 2*u-2) (hh : h ≤ 4*u-7) :
    0 < 2*u*u-u-1+(5-u)*j-h := by
  have h0 := mul_le_mul_of_nonpos_left hj (show 5-u ≤ 0 by omega)
  nlinarith only [h0,hu,hh]

end Erdos552

#print axioms Erdos552.double_optimizer_tie
#print axioms Erdos552.double_optimizer_intersection
#print axioms Erdos552.double_optimizer_T_row
#print axioms Erdos552.double_optimizer_high_row
#print axioms Erdos552.double_optimizer_mid_row
#print axioms Erdos552.double_optimizer_low_row
#print axioms Erdos552.double_optimizer_zero_row_max
#print axioms Erdos552.double_optimizer_zero_row_min
#print axioms Erdos552.double_optimizer_param_formulas
#print axioms Erdos552.double_optimizer_K_range
#print axioms Erdos552.double_optimizer_K_positive
#print axioms Erdos552.double_optimizer_K_negative
#print axioms Erdos552.double_optimizer_mid_gap
#print axioms Erdos552.double_optimizer_low_gap
