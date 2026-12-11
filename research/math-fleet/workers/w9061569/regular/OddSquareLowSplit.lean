import Mathlib

namespace Erdos552

theorem odd_low_split_signed_sum (ell a tau tb S SM SC : ℝ)
    (hS : S = -(a+1)*ell-tb+tau/2)
    (hM : SM = -2*ell-2*tb+tau)
    (h : S = SM+SC) :
    SC = -(a-1)*ell+tb-tau/2 := by
  linarith

theorem odd_low_split_positive_negative_counts
    (a tau tb P N PM NM PC NC : ℝ)
    (hP : 2*P = a-2-tb) (hN : 2*N = 3*a+tb-tau)
    (hPsplit : P = PM+PC) (hNsplit : N = NM+NC)
    (hSM : PM-NM = tau-2-2*tb)
    (hPM : 0 ≤ PM) (hNM : 0 ≤ NM) :
    4*PC ≤ 2*a-2-tau ∧ 4*NC ≤ 6*a-2-tau := by
  constructor <;> linarith

theorem odd_two_cut_signed_low_bound
    (a tau tb V VC S : ℝ)
    (ha : 4 ≤ a) (htb : 0 ≤ tb) (htau : tau ≤ 2*a)
    (hV : V = 2*a-1-tau/2)
    (hS : S = a+1+tb-tau/2)
    (hVC : a-1-tb+tau/2 ≤ VC)
    (hcap : 2*(a^2-2*a-2+V+VC) ≤ V^2-S^2) :
    tau < a-6 := by
  have hm : 0 ≤ tb*(2*a-tau) := mul_nonneg htb (by linarith)
  have hq : 0 ≤ tb^2 := sq_nonneg _
  have hb : (a-2)*tau ≤ a^2-8*a+8 := by
    rw [hV, hS] at hcap
    nlinarith only [hcap, hVC, hm, hq]
  by_contra! hn
  have hz : 0 ≤ (a-2)*(tau-(a-6)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hz, hb]

theorem odd_two_cut_low_capacity_polynomial
    (a tau V VC PC NC : ℝ)
    (hPC : 0 ≤ PC) (hNC : 0 ≤ NC)
    (hp : 4*PC ≤ 2*a-2-tau) (hn : 4*NC ≤ 6*a-2-tau)
    (hV : V = 2*a-1-tau/2) (hVC : VC ≤ V)
    (hcap : a^2-2*a-2+V+VC ≤ 2*PC*NC+4*VC) :
    0 ≤ 4*a^2+32*a+4-(8*a+4)*tau+tau^2 := by
  have hprod : (4*PC)*(4*NC) ≤ (2*a-2-tau)*(6*a-2-tau) :=
    mul_le_mul hp hn (by linarith) (by linarith)
  nlinarith only [hprod, hcap, hV, hVC]

theorem odd_two_cut_crossing_U_middle_T
    (p j mT : ℤ) (hp : p ≤ 1) (hj : j = p)
    (hmid : 2 ≤ j+mT) : 1 ≤ mT := by omega

theorem odd_two_cut_small_even_exclusion
    (a tau : ℤ) (ha : 4 ≤ a) (hamax : a ≤ 10)
    (hmin : 4 ≤ tau) (hbound : tau < a-6) : False := by omega

theorem odd_two_cut_dual_parity
    (a k : ℤ) (ha : a % 2 = 1) (hk : k = a-1)
    (hodd : k % 2 = 1) : False := by omega

end Erdos552

#print axioms Erdos552.odd_low_split_signed_sum
#print axioms Erdos552.odd_low_split_positive_negative_counts
#print axioms Erdos552.odd_two_cut_signed_low_bound
#print axioms Erdos552.odd_two_cut_low_capacity_polynomial
#print axioms Erdos552.odd_two_cut_crossing_U_middle_T
#print axioms Erdos552.odd_two_cut_small_even_exclusion
#print axioms Erdos552.odd_two_cut_dual_parity
