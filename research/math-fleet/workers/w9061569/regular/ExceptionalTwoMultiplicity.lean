import Mathlib

namespace Erdos552

theorem exceptional_band_modular (d q delta gamma x : ℤ)
    (h : (2*d+1)*x=q*((2*d-2)*delta-2*gamma)) :
    (2*d+1) ∣ q*(3*delta+2*gamma) := by
  refine ⟨q*delta-x, ?_⟩
  linear_combination h

theorem exceptional_band_ledger
    (H d p q m k t v u w : ℤ)
    (hH : H ≠ 0)
    (h0 : m*p+k*q=H)
    (h1 : m*(2*u+3*t)+k*(2*w+3*v)=2*H*(d-1))
    (h2 : q*(2*u+3*t)=p*(2*w+3*v)) :
    2*u=2*p*(d-1)-3*t ∧ 2*w=2*q*(d-1)-3*v := by
  have hu : H*(2*u+3*t-2*p*(d-1))=0 := by
    linear_combination p*h1+k*h2-(2*u+3*t)*h0
  have hw : H*(2*w+3*v-2*q*(d-1))=0 := by
    linear_combination q*h1-m*h2-(2*w+3*v)*h0
  have hu' := (mul_eq_zero.mp hu).resolve_left hH
  have hw' := (mul_eq_zero.mp hw).resolve_left hH
  constructor <;> linarith

theorem exceptional_singleton_modular (d e k : ℤ)
    (h1 : 2*d=2*e^2+3*e+2)
    (h2 : 2*k*(2*e+1)=d*(2*d-3)) :
    (2*e+1) ∣ (8 : ℤ) := by
  refine ⟨(2*e+1)*(2*e+2)^2-2*(2*e+2)-16*k, ?_⟩
  have ha : 4*d=(2*e+1)*(2*e+2)+2 := by
    linear_combination 2*h1
  have hb : 8*d*(2*d-3) =
      (2*e+1)*((2*e+1)*(2*e+2)^2-2*(2*e+2))-8 := by
    linear_combination (4*d+(2*e+1)*(2*e+2)-4)*ha
  linear_combination hb+8*h2

theorem exceptional_positive_odd_divisor (e z : ℤ)
    (he : 0 < e) (h : (2*e+1)*z=8) : False := by
  have hz : 0 < z := by
    by_contra hn
    have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*e+1 by omega)
      (show z ≤ 0 by omega)
    omega
  have hbound := mul_nonneg (show 0 ≤ 2*e+1 by omega)
    (show 0 ≤ z-1 by omega)
  have he3 : e ≤ 3 := by nlinarith only [hbound,h]
  interval_cases e <;> norm_num at h <;> omega

theorem exceptional_three_root_profile (y a b : ℤ)
    (hy : 0 ≤ y) (ha : 1 ≤ a)
    (h1 : 3*a=(y-2)^2+2)
    (h2 : 3-y=a*b) :
    (y=1 ∧ a=1 ∧ b=2) ∨ (y=3 ∧ a=1 ∧ b=0) := by
  have hy3 : y ≤ 3 := by
    by_contra hn
    have hb : b < 0 := by
      by_contra hbn
      have hp := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ b by omega)
      omega
    have hp := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -b-1 by omega)
    have hgap : y-3 < a := by
      nlinarith only [h1, sq_nonneg (2*y-7)]
    nlinarith only [hp,hgap,h2]
  interval_cases y
  · norm_num at h1 h2 ⊢
    have ha2 : a=2 := by omega
    rw [ha2] at h2
    omega
  · norm_num at h1 h2 ⊢
    have ha1 : a=1 := by omega
    rw [ha1] at h2
    omega
  · norm_num at h1
    omega
  · norm_num at h1 h2 ⊢
    have ha1 : a=1 := by omega
    rw [ha1] at h2
    omega

theorem exceptional_fractional_second (d w : ℤ)
    (h : 2*w=2*d+7 ∨ 2*w=6*d-3) : False := by omega

theorem exceptional_unbounded_singleton (a U : ℤ)
    (h : (a-1)*U=-(2*a-1)*(a^2-2*a+4)) :
    (a-1) ∣ (3 : ℤ) := by
  refine ⟨-2*a^2+3*a-7-U, ?_⟩
  linear_combination h

theorem exceptional_bounded_singleton (a : ℤ)
    (ha : 1 ≤ a) (h : (a-1)*(2*a^2-a+2)=0) : a=1 := by
  rcases mul_eq_zero.mp h with h0 | h0
  · omega
  · nlinarith only [h0, ha, sq_nonneg (2*a-1)]

theorem exceptional_discriminant_table (b c D : ℤ)
    (hb : b=1 ∨ b=3) (hc : c<0) (hl : -(b+3) ≤ 2*c)
    (h : D*c*(b+3)^2 =
      -(4*c^3+6*c^2*(b+3)+6*c*(b+3)^2+4*(b+3)^3)) :
    D=4 ∧ 2*c=-(b+3) := by
  rcases hb with rfl | rfl
  · have hc0 : -2 ≤ c := by omega
    have hc1 : c ≤ -1 := by omega
    interval_cases c <;> norm_num at h ⊢ <;> omega
  · have hc0 : -3 ≤ c := by omega
    have hc1 : c ≤ -1 := by omega
    interval_cases c <;> norm_num at h ⊢ <;> omega

theorem exceptional_fourth_division (h : ℤ) :
    6*h^6+30*h^5+82*h^4+135*h^3+166*h^2+156*h+72 =
      (h^2+h+2)*(6*h^4+24*h^3+46*h^2+41*h+33)+(41*h+6) := by
  ring

theorem exceptional_fourth_half_gap (h j W D R : ℤ)
    (he : h=2*j) (hD : 0<D) (hl : -D<R) (hu : R<D)
    (hr : D*(2*W-(6*h^4+24*h^3+46*h^2+41*h+33))=R) :
    False := by
  let z : ℤ := 2*W-(6*h^4+24*h^3+46*h^2+41*h+33)
  have hz : D*z=R := hr
  have hzero : z=0 := by
    by_contra hn
    by_cases hp : 0<z
    · have hh := mul_nonneg hD.le (show 0 ≤ z-1 by omega)
      nlinarith only [hh,hz,hu]
    · have hh := mul_nonneg hD.le (show 0 ≤ -z-1 by omega)
      nlinarith only [hh,hz,hl]
  have hpar : 2*W =
      6*h^4+24*h^3+46*h^2+41*h+33 := by
    dsimp [z] at hzero
    omega
  rw [he] at hpar
  have hodd : 2*(W-(48*j^4+96*j^3+92*j^2+41*j+16))=1 := by
    linear_combination hpar
  omega

end Erdos552

#print axioms Erdos552.exceptional_band_modular
#print axioms Erdos552.exceptional_band_ledger
#print axioms Erdos552.exceptional_singleton_modular
#print axioms Erdos552.exceptional_positive_odd_divisor
#print axioms Erdos552.exceptional_three_root_profile
#print axioms Erdos552.exceptional_fractional_second
#print axioms Erdos552.exceptional_unbounded_singleton
#print axioms Erdos552.exceptional_bounded_singleton
#print axioms Erdos552.exceptional_discriminant_table
#print axioms Erdos552.exceptional_fourth_division
#print axioms Erdos552.exceptional_fourth_half_gap
