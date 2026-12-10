import Mathlib

namespace Erdos552

theorem fan_opt_consecutive (x : ℤ) : 0 ≤ x*(x+1) := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem fan_optimized_supporting_line (p f eta : ℤ) (he : eta=0 ∨ eta=1) :
    (2*p-1)*f*(f-1)-p*(p-1)*(1-eta) ≤ 2*p*(f*f-f*eta) := by
  rcases he with h | h
  · rw [h]
    nlinarith only [fan_opt_consecutive (f+p-1)]
  · rw [h]
    nlinarith only [fan_opt_consecutive (f-1)]

theorem fan_optimized_supporting_sum {V : Type*} (S : Finset V) (p : ℤ) (f eta : V → ℤ)
    (he : ∀ x ∈ S, eta x=0 ∨ eta x=1) :
    (∑ x ∈ S, ((2*p-1)*f x*(f x-1)-p*(p-1)*(1-eta x))) ≤
      ∑ x ∈ S, 2*p*(f x*f x-f x*eta x) := by
  exact Finset.sum_le_sum (fun x hx => fan_optimized_supporting_line p (f x) (eta x) (he x hx))

theorem fan_optimized_ledger (p t u I Q q R ell m a Delta e w E C D M V V0 Tdef : ℤ)
    (hp : 1 ≤ p)
    (hweighted : (t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a)+Tdef ≤ E-C)
    (hdefect : (2*p-1)*Delta-p*(p-1)*V ≤ 2*p*Tdef)
    (hsplit : 2*e+Delta+2*u*(R+ell)=Q*q+w)
    (hv : V=(1+I)*q+V0-ell) (hinternal : e ≤ D*(M+1)+ell) :
    (2*p*(t-(1+I)*u)-Q-p*(p-1)*(1+I))*q+2*u*R+
      (2*u*(p+1)+p*(p-1)-2*p*(I+3)+2)*ell+2*p*u*(m-a) ≤
      2*p*(E-C)+2*(2*p-1)*D*(M+1)-(2*p-1)*w+p*(p-1)*V0 := by
  have hw := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ 2*p by omega)
  have hs := congrArg (fun x : ℤ => (2*p-1)*x) hsplit
  have hv' := congrArg (fun x : ℤ => p*(p-1)*x) hv
  have he := mul_le_mul_of_nonneg_left hinternal (show 0 ≤ 2*(2*p-1) by omega)
  nlinarith only [hw, hdefect, hs, hv', he]

theorem fan_optimized_ell_nonneg (p u I : ℤ) (hp : 1 ≤ p) (hu : 2 ≤ u)
    (hI : I=0 ∨ I=1) : 0 ≤ 2*u*(p+1)+p*(p-1)-2*p*(I+3)+2 := by
  have h₁ := mul_nonneg (show 0 ≤ 2*(p+1) by omega) (show 0 ≤ u-2 by omega)
  have h₂ := fan_opt_consecutive (p-3)
  rcases hI with h | h
  · rw [h]
    nlinarith only [h₁,h₂,hp]
  · rw [h]
    nlinarith only [h₁,h₂]

theorem fan_optimized_exclusion (p q t u I Q R ell m a K : ℤ)
    (hp : 1 ≤ p) (hq : 0 ≤ q) (hu : 2 ≤ u) (hI : I=0 ∨ I=1)
    (hR : 0 ≤ R) (hell : 0 ≤ ell) (ha : a ≤ m)
    (hg : Q < 2*p*(t-2*u-p+1)) (hK : K < q)
    (hbudget : (2*p*(t-(1+I)*u)-Q-p*(p-1)*(1+I))*q+2*u*R+
      (2*u*(p+1)+p*(p-1)-2*p*(I+3)+2)*ell+2*p*u*(m-a) ≤ K) : False := by
  have hgap0 : 1 ≤ 2*p*(t-2*u-p+1)-Q := by omega
  have hpu := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ u by omega)
  have hpp := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ p-1 by omega)
  have hgap : 1 ≤ 2*p*(t-(1+I)*u)-Q-p*(p-1)*(1+I) := by
    rcases hI with h | h
    · rw [h]
      nlinarith only [hgap0,hpu,hpp]
    · rw [h]
      nlinarith only [hgap0]
  have h₁ := mul_le_mul_of_nonneg_right hgap hq
  have h₂ := mul_nonneg (show 0 ≤ 2*u by omega) hR
  have h₃ := mul_nonneg (fan_optimized_ell_nonneg p u I hp hu hI) hell
  have h₄ := mul_nonneg (mul_nonneg (show 0 ≤ 2*p by omega) (show 0 ≤ u by omega))
    (show 0 ≤ m-a by omega)
  nlinarith only [h₁,h₂,h₃,h₄,hbudget,hK]

theorem fan_optimized_maximum (p k : ℤ) (h : 2*p=k+2) :
    2*(2*p*(k-p+1))=k*(k+2) := by
  linear_combination (k-2*p)*h

theorem fan_optimized_polynomial (t s u : ℤ) :
    2*(t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u)-(t-2*u)*(t-2*u+2)
      = t*t+2*(t-2)*u*u+2*(2*s-2*t*t-t)*u := by ring

end Erdos552

#print axioms Erdos552.fan_opt_consecutive
#print axioms Erdos552.fan_optimized_supporting_line
#print axioms Erdos552.fan_optimized_supporting_sum
#print axioms Erdos552.fan_optimized_ledger
#print axioms Erdos552.fan_optimized_ell_nonneg
#print axioms Erdos552.fan_optimized_exclusion
#print axioms Erdos552.fan_optimized_maximum
#print axioms Erdos552.fan_optimized_polynomial
