import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldSpectrumField
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem frobenius_gcd_descent {n j k : ℕ} (hn : n≠0) (hk : Nat.gcd n j∣k)
    (x : GaloisField 2 n) (hx : x≠0) (hj : x^(2^j)=x) : x^(2^k)=x := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hnP : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  have hpos : 0 < (2:ℕ)^j:=Nat.two_pow_pos _
  have hjP : x^(2^j-1)=1 := by
    apply mul_right_cancel₀ hx
    rw [←pow_succ,show 2^j-1+1=2^j by omega,one_mul,hj]
  have hd:=Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hnP) (orderOf_dvd_of_pow_eq_one hjP)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
  obtain ⟨r,hr⟩:=hd.trans (subfield_mersenne_dvd hk)
  have hpk : x^(2^k-1)=1:=by rw [hr,pow_mul,pow_orderOf_eq_one,one_pow]
  have hp : 0 < (2:ℕ)^k:=Nat.two_pow_pos _
  calc
    x^(2^k)=x^((2^k-1)+1):=by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k)]
    _ = x:=by rw [pow_succ,hpk,one_mul]

end

section

open OMA.S_oeis_a401119

theorem negative_gold_evaluation {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (x : GaloisField 2 n) (hx : x≠0) : x^d=(x*x^(2^k))⁻¹ := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨r,hr⟩:=hM
  apply mul_right_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx))
  rw [inv_mul_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx)),
    show x*x^(2^k)=x^(2^k+1) by rw [pow_succ,mul_comm],←pow_add,hr,pow_mul,hp,one_pow]

theorem moebius_three_edges {K : Type*} [Field K] [CharP K 2] {x y z w : K}
    (h1 : (x+1)*y=1) (h2 : (y+1)*z=1) (h3 : (z+1)*w=1) : w=x := by
  have hy : y≠0:=by intro e;rw [e,mul_zero] at h1;exact zero_ne_one h1
  have hz : z+1≠0:=by intro e;rw [e,zero_mul] at h3;exact zero_ne_one h3
  have hxy : x*y=y+1 := by
    have a:=congrArg (fun u : K=>u+y) h1
    simpa only [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm 1 y] using a
  have hzx : z*x=x+1 := by
    apply mul_right_cancel₀ hy
    rw [mul_assoc,hxy,mul_comm z (y+1),h2,h1]
  apply mul_left_cancel₀ hz
  rw [h3,add_mul,one_mul,hzx,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem negative_gold_cubic_descent {K : Type*} [Field K] [CharP K 2]
    (S : K →+* K) (x : K) (h : (x+1)*S x=1 ∨ (S x+1)*x=1) :
    S (S (S x))=x := by
  rcases h with h|h
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact moebius_three_edges h h2 h3
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact (moebius_three_edges h3 h2 h).symm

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

section

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem finite_subfield_is_frobenius_fixed {u n : ℕ} (hu : 0 < u)
    (f : GaloisField 2 u →+* GaloisField 2 n) :
    Set.range f={x : GaloisField 2 n | x^(2^u)=x} := by
  classical
  let K:=GaloisField 2 u
  let L:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite _
  let _ : Fintype L:=Fintype.ofFinite _
  have hcard : Fintype.card K=2^u := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 u hu.ne'
  have hsub : Set.range f ⊆ {x:L | x^(2^u)=x} := by
    rintro _ ⟨x,rfl⟩
    change (f x)^(2^u)=f x
    rw [←map_pow,←hcard,FiniteField.pow_card]
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [Set.ncard_range_of_injective f.injective,GaloisField.card 2 u hu.ne']
  let P : L[X]:=X^(2^u)-X
  have hdeg : P.natDegree=2^u := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_X,natDegree_X_pow];exact Nat.one_lt_two_pow hu.ne'),natDegree_X_pow]
  have hp : P≠0:=by intro e;rw [e,natDegree_zero] at hdeg;have := Nat.two_pow_pos u;omega
  have hset : {x:L | x^(2^u)=x}={x:L | P.eval x=0} := by ext x;simp [P]
  rw [hset,finite_field_exact_root_count]
  exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right (X^(Fintype.card L)-X) P) hp).trans_eq hdeg

theorem fiber_one_subfield_descent {u n d : ℕ} (hu : 0 < u)
    (f : GaloisField 2 u →+* GaloisField 2 n)
    (hh : ∀ x∈differenceFiber d (1:GaloisField 2 n) 1, x^(2^u)=x) :
    (differenceFiber d (1:GaloisField 2 n) 1).ncard =
      (differenceFiber d (1:GaloisField 2 u) 1).ncard := by
  have him : f '' differenceFiber d (1:GaloisField 2 u) 1=differenceFiber d 1 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (f y+1)^d+(f y)^d=1
      simpa only [map_add,map_pow,map_one] using congrArg f (show (y+1)^d+y^d=1 from hy)
    · intro h
      have hfix:=hh x h
      have hr : x∈Set.range f:=by rw [finite_subfield_is_frobenius_fixed hu f];exact hfix
      obtain ⟨y,rfl⟩:=hr
      refine ⟨y,?_,rfl⟩
      apply f.injective
      simpa only [map_add,map_pow,map_one] using (show (f y+1)^d+(f y)^d=1 from h)
  rw [←him,Set.ncard_image_of_injective _ f.injective]

def goldBranchA {K : Type*} [Field K] (t : ℕ) : Set K:={x | (x^(2^t)+1)*x=1}

end

end MathFleet.W23.A401119
