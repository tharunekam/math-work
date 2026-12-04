import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldCycleField
import FleetResearch.W23.A401119.GoldCyclePoly
import FleetResearch.W23.A401119.GoldCycleBranches
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem gold_quadratic_count {K : Type*} [Field K] [CharP K 2] [Finite K] {z : K}
    (hz1 : z≠1) (hz : z^3=1) : Set.ncard {x:K | x*(x+1)=1}=2 := by
  have hfactor : (z-1)*(z^2+z+1)=0:=by linear_combination hz
  have hp:=(mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z*(z+1)=1 :=by
    rw [show z*(z+1)=z^2+z by ring]
    exact CharTwo.add_eq_zero.mp hp
  have heq : {x : K | x*(x+1)=1}=({z,z+1}:Set K) := by
    ext x
    constructor
    · intro h
      change x*(x+1)=1 at h
      have hzero : (x-z)*(x-(z+1))=0 := by
        linear_combination h-hprod-(x*(z+1)-z*(z+1))*(CharTwo.add_self_eq_zero (1:K))
      rcases mul_eq_zero.mp hzero with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl|rfl)
      · exact hprod
      · change (z+1)*((z+1)+1)=1
        rw [CharTwo.add_cancel_right,mul_comm,hprod]
  rw [heq,Set.ncard_pair]
  exact fun e => zero_ne_one (add_left_cancel ((add_zero z).trans e))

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

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem negative_gold_projective_union {n d t : ℕ} (hn : n≠0) (hd : d≠0)
    (hM : 2^n-1∣d+(2^t+1)) :
    differenceFiber d (1:GaloisField 2 n) 1 =
      insert 0 (insert 1 (goldBranchA t ∪ goldBranchB t)) := by
  ext x
  by_cases h0 : x=0
  · subst x;simp [differenceFiber,hd]
  by_cases h1 : x=1
  · subst x;simp [differenceFiber,CharTwo.add_self_eq_zero,hd]
  have h1':x+1≠0:=add_one_ne_zero_of_ne_one h1
  have a : x^(2^t)≠0:=pow_ne_zero _ h0
  have b : x^(2^t)+1≠0 := by
    rw [←one_pow (2^t),←add_pow_char_pow]
    exact pow_ne_zero _ h1'
  simp only [Set.mem_insert_iff,h0,h1,false_or,Set.mem_union,goldBranchA,goldBranchB,Set.mem_setOf_eq]
  change (x+1)^d+x^d=1 ↔ _ 
  rw [negative_gold_evaluation hn hM _ h1',negative_gold_evaluation hn hM _ h0,
    add_pow_char_pow,one_pow,add_comm,reciprocal_sum_two_factors (mul_ne_zero h0 a) (mul_ne_zero h1' b),or_comm]

theorem negative_gold_exact_even_cubic {t d : ℕ} (ht : 0 < t) (he : Even t) (hd : d≠0)
    (hM : 2^(3*t)-1∣d+(2^t+1)) :
    (differenceFiber d (1:GaloisField 2 (3*t)) 1).ncard=2*2^t+2 := by
  let K:=GaloisField 2 (3*t)
  let A:Set K:=goldBranchA t
  let B:Set K:=goldBranchB t
  have hA : A.ncard=2^t+1:=gold_moebius_branch_count t ht
  have hB : B.ncard=A.ncard := by
    change (goldBranchB t : Set K).ncard=A.ncard
    rw [←gold_branch_translate,Set.ncard_image_of_injective _ (fun _ _ h=>add_right_cancel h)]
  have hi : A∩B={x:K | x*(x+1)=1} := by ext x;exact gold_branches_meet he x
  obtain ⟨z,_,hz1,hz⟩:=exists_nontrivial_cube_root (by omega : 2 ≤ 3*t) (he.mul_left 3)
  have hC : (A∩B).ncard=2:=by rw [hi];exact gold_quadratic_count hz1 hz
  have hsum:=Set.ncard_union_add_ncard_inter A B
  have h01 : (0:K)∉insert 1 (A∪B) := by
    simp [A,B,goldBranchA,goldBranchB,zero_pow (Nat.two_pow_pos t).ne']
  have h11 : (1:K)∉A∪B := by simp [A,B,goldBranchA,goldBranchB,CharTwo.add_self_eq_zero]
  rw [negative_gold_projective_union (by omega) hd hM]
  change (insert 0 (insert 1 (A∪B))).ncard=_
  rw [Set.ncard_insert_of_notMem h01,Set.ncard_insert_of_notMem h11]
  omega

end

section

open OMA.S_oeis_a401119

theorem gold_cubic_union_count {t : ℕ} (ht : 0 < t) (he : Even t) :
    (insert 0 (insert 1 (goldBranchA t ∪ goldBranchB t)) : Set (GaloisField 2 (3*t))).ncard=2*2^t+2 := by
  let q:ℕ:=2^t
  let d:ℕ:=(2^(3*t)-2)*(q+1)
  have hQ : 8 ≤ (2:ℕ)^(3*t):=Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 3*t)
  have hd : d≠0:=mul_ne_zero (by omega) (by omega)
  have hM : 2^(3*t)-1∣d+(2^t+1) := by
    refine ⟨q+1,?_⟩
    change (2^(3*t)-2)*(q+1)+(q+1)=(2^(3*t)-1)*(q+1)
    rw [show 2^(3*t)-1=(2^(3*t)-2)+1 by omega,Nat.add_mul,one_mul]
  rw [←negative_gold_projective_union (by omega : 3*t≠0) hd hM]
  exact negative_gold_exact_even_cubic ht he hd hM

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

theorem negative_gold_general_cubic_fiber {n t d k : ℕ} (ht : 0 < t) (he : Even t)
    (hn : 0 < n) (hdiv : 3*t∣n) (hdesc : Nat.gcd n (3*k)∣3*t)
    (hk : k%(3*t)=t ∨ k%(3*t)=2*t) (hd : d≠0) (hM : 2^n-1∣d+(2^k+1)) :
    (differenceFiber d (1:GaloisField 2 n) 1).ncard=2*2^t+2 := by
  obtain ⟨f⟩:=galoisField_subfield_embeds (by omega : 3*t≠0) hn.ne' hdiv
  rw [fiber_one_subfield_descent (by omega : 0 < 3*t) f.toRingHom]
  · rw [negative_gold_projective_union (by omega) hd ((subfield_mersenne_dvd hdiv).trans hM),
      gold_branches_step ht hk]
    exact gold_cubic_union_count ht he
  · intro x hx
    by_cases h0 : x=0
    · rw [h0,zero_pow (Nat.two_pow_pos _).ne']
    by_cases h1 : x=1
    · rw [h1,one_pow]
    exact frobenius_gcd_descent hn.ne' hdesc x h0
      (negative_gold_fiber_one_descends hn.ne' hM x h0 (add_one_ne_zero_of_ne_one h1) hx)

end

end MathFleet.W23.A401119
