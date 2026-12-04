import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldCubicField
import FleetResearch.W23.A401119.GoldCubicRoots
import FleetResearch.W23.A401119.GoldCubicBranches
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

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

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

end MathFleet.W23.A401119
