import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativePowerField
import FleetResearch.W23.A401119.NegativePowerRoots
import FleetResearch.W23.A401119.NegativePowerDescent
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem reciprocal_sum_two_factors {K : Type*} [Field K] [CharP K 2] {x y : K}
    (ha : x*y≠0) (hb : (x+1)*(y+1)≠0) :
    (x*y)⁻¹+((x+1)*(y+1))⁻¹=1 ↔ (x+1)*y=1 ∨ (y+1)*x=1 := by
  let a:=x*y
  let b:=(x+1)*(y+1)
  have cl : (a*b)*(a⁻¹+b⁻¹)=a+b := by
    rw [mul_add,show a*b*a⁻¹=b*(a*a⁻¹) by ring,show a*b*b⁻¹=a*(b*b⁻¹) by ring,
      mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,mul_one,mul_one,add_comm]
  have hclear : a⁻¹+b⁻¹=1 ↔ a+b=a*b := by
    constructor
    · intro h
      rwa [h,mul_one,eq_comm] at cl
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero ha hb)
      rw [cl,mul_one,h]
  have hprod : ((x+1)*y+1)*((y+1)*x+1)=(a+b)+(a*b) := by dsimp [a,b];ring
  change a⁻¹+b⁻¹=1 ↔ _
  rw [hclear,←CharTwo.add_eq_zero,←hprod,mul_eq_zero,CharTwo.add_eq_zero,CharTwo.add_eq_zero]

theorem negative_gold_fiber_one_descends {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (x : GaloisField 2 n) (hx : x≠0) (hx1 : x+1≠0)
    (hd : (x+1)^d+x^d=1) : x^(2^(3*k))=x := by
  let K:=GaloisField 2 n
  let S:=iterateFrobenius K 2 k
  have hy : S x≠0:=(map_ne_zero S).mpr hx
  have hy1 : S x+1≠0:=by simpa only [map_add,map_one] using (map_ne_zero S).mpr hx1
  have hc : (x*S x)⁻¹+((x+1)*(S x+1))⁻¹=1 := by
    rw [negative_gold_evaluation hn hM _ hx1,negative_gold_evaluation hn hM _ hx,add_pow_char_pow,
      one_pow,add_comm] at hd
    exact hd
  have h:=negative_gold_cubic_descent S x
    ((reciprocal_sum_two_factors (mul_ne_zero hx hy) (mul_ne_zero hx1 hy1)).mp hc)
  change ((x^(2^k))^(2^k))^(2^k)=x at h
  rwa [←pow_mul,←pow_mul,←pow_add,←pow_add,show k+k+k=3*k by omega] at h

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem negative_gold_one_fixed_four {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (hk : Nat.gcd n (3*k)∣k) (x : GaloisField 2 n) (hd : (x+1)^d+x^d=1) : x^4=x := by
  by_cases hx : x=0
  · rw [hx,zero_pow (by decide : 4≠0)]
  by_cases hx1 : x+1=0
  · have h:=CharTwo.add_eq_zero.mp hx1
    rw [h,one_pow]
  have hF:=frobenius_gcd_descent hn hk x hx (negative_gold_fiber_one_descends hn hM x hx hx1 hd)
  rw [negative_gold_evaluation hn hM _ hx1,negative_gold_evaluation hn hM _ hx,add_pow_char_pow,
    one_pow,hF,add_comm] at hd
  have hv:=(reciprocal_sum_two_factors (mul_ne_zero hx hx) (mul_ne_zero hx1 hx1)).mp hd
  have he : (x+1)*x=1:=hv.elim id id
  have hsq : x^2=x+1 := by
    have hh:=congrArg (fun z : GaloisField 2 n=>z+x) he
    simpa only [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,pow_two,add_comm 1 x] using hh
  have h3 : x^3=1:=by rw [pow_succ,hsq,he]
  rw [pow_succ,h3,one_mul]

theorem negative_gold_complete_one_fiber_noncubic {n d k : ℕ} (hn : n≠0) (he : Even n)
    (hd : d≠0) (hu : d%3≠0) (hM : 2^n-1∣d+(2^k+1)) (hk : Nat.gcd n (3*k)∣k) :
    (differenceFiber d (1:GaloisField 2 n) 1).ncard=4 := by
  classical
  let K:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite K
  let P : K[X]:=X^4-X
  have hdeg : P.natDegree=4 := by dsimp [P];compute_degree!
  have hp : P≠0 := by intro h;rw [h,natDegree_zero] at hdeg;omega
  have hsub : differenceFiber d (1:K) 1 ⊆ {x : K | P.eval x=0} := by
    intro x h
    change P.eval x=0
    simp only [P,eval_sub,eval_pow,eval_X,sub_eq_zero]
    exact negative_gold_one_fixed_four hn hM hk x h
  have hbound:=Set.ncard_le_ncard hsub
  rw [finite_field_exact_root_count] at hbound
  have hc:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right (X^(Fintype.card K)-X) P) hp
  apply le_antisymm ((hbound.trans hc).trans_eq hdeg)
  obtain ⟨f⟩:=galoisField_subfield_embeds (t:=2) (by decide) hn (even_iff_two_dvd.mp he)
  have hs:=differenceFiber_map_le f.toRingHom d 1 1
  rw [degree_two_fiber_one_full hd hu,Set.ncard_univ,GaloisField.card 2 2 (by decide),map_one] at hs
  exact hs

end

end MathFleet.W23.A401119
