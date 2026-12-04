import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticScaling
import FleetResearch.W23.A401119.QuinticField
import FleetResearch.W23.A401119.QuinticClearing
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem quintic_fiber_polynomial_bound {K:Type*} [Field K] [Finite K]
    (s:Set K) (P:K[X]) (hp:P≠0) (hdeg:P.natDegree≤10)
    (hroot:∀ x∈s,P.eval x=0) : s.ncard ≤ 10 := by
  classical
  have hs : s ⊆ (P.roots.toFinset:Set K):=by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot x hx))
  exact (Set.ncard_le_ncard hs).trans (by
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg))

theorem negative_quintic_fiber_le_ten {n d:ℕ} (hn:n≠0) (hd:d≠0)
    (hM:2^n-1∣d+5) (b:GaloisField 2 n) :
    (differenceFiber d 1 b).ncard ≤ 10 := by
  let K:=GaloisField 2 n
  let T:K[X]:=X^2+X
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  by_cases hb : b=1
  · subst b
    let P:K[X]:=T*(T+1)*(T^3+T+1)
    have hdeg : P.natDegree=10:=by dsimp [P,T];compute_degree!
    have hp : P≠0:=fun e=>by rw [e,natDegree_zero] at hdeg;omega
    apply quintic_fiber_polynomial_bound _ P hp hdeg.le
    intro x hx
    change (x+1)^d+x^d=1 at hx
    by_cases h0:x=0
    · simp [P,T,h0]
    by_cases h1:x+1=0
    · have ht : x^2+x=0:=by rw [show x^2+x=x*(x+1) by ring,h1,mul_zero]
      simp [P,T,ht]
    let t:=x^2+x
    have H:=negative_quintic_clear hn hM x h0 h1
    rw [hx,one_mul] at H
    change t^5=t^2+t+1 at H
    have hf : (t+1)^2*(t^3+t+1)=0 := by
      rw [as_square_add,one_pow]
      linear_combination H+(t^3+t^2+t+1)*hc
    have he : t*(t+1)*(t^3+t+1)=0 := by
      rcases mul_eq_zero.mp hf with h|h
      · have hh : t+1=0:=by by_contra e;exact (pow_ne_zero 2 e) h
        rw [hh,mul_zero,zero_mul]
      · rw [h,mul_zero]
    simpa only [P,T,eval_mul,eval_add,eval_pow,eval_X,eval_one] using he
  · let P:K[X]:=C b*T^5+(T^2+T+1)
    have hp:P≠0:=by
      intro e
      have H:=congrArg (Polynomial.eval (0:K)) e
      simpa [P,T] using H
    have hdeg:P.natDegree ≤ 10:=by dsimp [P,T];compute_degree
    apply quintic_fiber_polynomial_bound _ P hp hdeg
    intro x hx
    change (x+1)^d+x^d=b at hx
    have h0:x≠0:=by intro e;rw [e,zero_add,one_pow,zero_pow hd,add_zero] at hx;exact hb hx.symm
    have h1:x+1≠0:=by
      intro e
      have he:x=1:=CharTwo.add_eq_zero.mp e
      rw [e,zero_pow hd,he,one_pow,zero_add] at hx
      exact hb hx.symm
    have H:=negative_quintic_clear hn hM x h0 h1
    rw [hx] at H
    simp only [P,T,eval_mul,eval_add,eval_pow,eval_X,eval_one,eval_C,H,CharTwo.add_self_eq_zero]

theorem negative_quintic_uniformity_le_ten {n d:ℕ} (hn:n≠0) (hd:d≠0) (hM:2^n-1∣d+5) :
    diffUnif n d ≤ 10 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨b,rfl⟩
    exact negative_quintic_fiber_le_ten hn hd hM b

end

end MathFleet.W23.A401119
