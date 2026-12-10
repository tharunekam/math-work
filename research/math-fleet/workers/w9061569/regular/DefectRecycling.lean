import Mathlib

namespace Erdos552

theorem fan_internal_pair_capacity (x y : ℤ)
    (hx : x ≤ 1) (hy : y ≤ 1) (h : x = 0 ∨ y = 0) : x+y ≤ 1 := by
  rcases h with h | h <;> omega

theorem fan_recycle_half_defect (f eta : ℤ) (he : eta=0 ∨ eta=1) :
    f*(f-1) ≤ 2*(f*f-f*eta) := by
  rcases he with h | h
  · rw [h]
    by_cases hf : 0 ≤ f
    · nlinarith only [mul_nonneg hf (show 0 ≤ f+1 by omega)]
    · nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show f ≤ 0 by omega)
        (show f+1 ≤ 0 by omega)]
  · rw [h]
    by_cases hf : f ≤ 0
    · nlinarith only [mul_nonneg_of_nonpos_of_nonpos hf (show f-1 ≤ 0 by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ f by omega) (show 0 ≤ f-1 by omega)]

theorem fan_recycle_half_sum {V : Type*} (S : Finset V) (f eta : V → ℤ)
    (he : ∀ x ∈ S, eta x=0 ∨ eta x=1) :
    (∑ x ∈ S, f x*(f x-1)) ≤ 2*(∑ x ∈ S, (f x*f x-f x*eta x)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x hx => fan_recycle_half_defect (f x) (eta x) (he x hx))

theorem fan_recycled_ledger (t u I Q q R ell m a Delta e w E C D M : ℤ)
    (hweighted : 2*((t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a))+Delta ≤ 2*(E-C))
    (hsplit : 2*e+Delta+2*u*(R+ell)=Q*q+w)
    (hinternal : e ≤ D*(M+1)+ell) :
    (2*t-2*(1+I)*u-Q)*q+2*u*R+(4*u-2*I-4)*ell+2*u*(m-a)
      ≤ 2*(E-C+D*(M+1))-w := by
  nlinarith only [hweighted, hsplit, hinternal]

theorem fan_recycled_exclusion (q t u I Q R ell m a K : ℤ)
    (hq : 0 ≤ q) (hu : 2 ≤ u) (hI : I=0 ∨ I=1)
    (hR : 0 ≤ R) (hell : 0 ≤ ell) (ha : a ≤ m)
    (hg : Q < 2*(t-2*u)) (hK : K < q)
    (hbudget : (2*t-2*(1+I)*u-Q)*q+2*u*R+(4*u-2*I-4)*ell+2*u*(m-a) ≤ K) : False := by
  have hgap : 1 ≤ 2*t-2*(1+I)*u-Q := by
    rcases hI with h | h <;> rw [h] <;> omega
  have hcoef : 0 ≤ 4*u-2*I-4 := by
    rcases hI with h | h <;> omega
  have h₁ := mul_le_mul_of_nonneg_right hgap hq
  have h₂ := mul_nonneg (show 0 ≤ 2*u by omega) hR
  have h₃ := mul_nonneg hcoef hell
  have h₄ := mul_nonneg (show 0 ≤ 2*u by omega) (show 0 ≤ m-a by omega)
  linarith only [h₁,h₂,h₃,h₄,hbudget,hK]

theorem fan_recycled_square_separation (r t b s j u : ℤ)
    (ht : t=r*r) (hb : b=t-r)
    (hs : 2*(s-1)=2*t+2*t*b+b+4*j) :
    t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u-t+2*u
      = t*(u-r)^2+(4*j-r+2)*u := by
  rw [hs]
  subst b
  subst t
  ring

end Erdos552

#print axioms Erdos552.fan_internal_pair_capacity
#print axioms Erdos552.fan_recycle_half_defect
#print axioms Erdos552.fan_recycle_half_sum
#print axioms Erdos552.fan_recycled_ledger
#print axioms Erdos552.fan_recycled_exclusion
#print axioms Erdos552.fan_recycled_square_separation
