import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldSpectrumField
import FleetResearch.W23.A401119.GoldSpectrumFrobenius
import FleetResearch.W23.A401119.GoldSpectrumCubic
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

noncomputable def goldProjectivePolynomial (K : Type*) [CommRing K] (t : ℕ) : K[X] :=
  X^(2^t+1)+(X+1)

theorem add_one_binary_power_ring {R : Type*} [CommRing R] (h2 : (1:R)+1=0)
    (z : R) (k : ℕ) : (z+1)^(2^k)=z^(2^k)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul,pow_mul,ih]
    linear_combination z^(2^k)*h2

theorem signed_moebius_edges_in_ring {R : Type*} [CommRing R] {x y z w : R}
    (a : (x+1)*y=-1) (b : (y+1)*z=-1) (c : (z+1)*w=-1) : w=x := by
  have e : z*x+x+1=0 := by linear_combination (x+1)*b-z*a
  linear_combination w*e-x*c

theorem gold_projective_factor {K : Type*} [Field K] [CharP K 2] (t : ℕ) :
    goldProjectivePolynomial K t ∣ (X^(2^(3*t))-X : K[X]) := by
  let P:=goldProjectivePolynomial K t
  let R:=AdjoinRoot P
  let z:=AdjoinRoot.root P
  let q:ℕ:=2^t
  have h2 : (1:R)+1=0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (AdjoinRoot.of P) (CharTwo.add_self_eq_zero (1:K))
  have neg : (-1:R)=1:=neg_eq_iff_add_eq_zero.mpr h2
  have a : (z^q+1)*z=-1 := by
    have hh:=AdjoinRoot.mk_self (f:=P)
    change AdjoinRoot.mk P ((X:K[X])^(2^t+1)+(X+1))=0 at hh
    simp only [map_add,map_one,map_pow,AdjoinRoot.mk_X] at hh
    change z^(q+1)+(z+1)=0 at hh
    rw [pow_succ] at hh
    linear_combination hh
  have turn {u v : R} (e : (u+1)*v=-1) : (u^q+1)*v^q=-1 := by
    rw [neg] at e ⊢
    have hh:=congrArg (fun x:R=>x^q) e
    simpa only [mul_pow,one_pow,add_one_binary_power_ring h2 _ t] using hh
  have b:=turn a
  have c:=turn b
  have period:=(signed_moebius_edges_in_ring c b a).symm
  change ((z^q)^q)^q=z at period
  rw [←pow_mul,←pow_mul] at period
  have hQ : q*q*q=2^(3*t) := by
    dsimp [q]
    rw [←pow_add,←pow_add,show t+t+t=3*t by omega]
  rw [hQ] at period
  apply (AdjoinRoot.mk_eq_zero (f:=P)).mp
  simp only [map_sub,map_pow,AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr period

theorem gold_projective_natDegree {K : Type*} [Field K] (t : ℕ) :
    (goldProjectivePolynomial K t).natDegree=2^t+1 := by
  have hh : (X+1 : K[X]).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    simp
  have hp:=Nat.two_pow_pos t
  rw [goldProjectivePolynomial,natDegree_add_eq_left_of_natDegree_lt (by
    rw [natDegree_X_pow];omega),natDegree_X_pow]

theorem gold_moebius_branch_count (t : ℕ) (ht : 0 < t) :
    Set.ncard {x : GaloisField 2 (3*t) | (x^(2^t)+1)*x=1}=2^t+1 := by
  let K:=GaloisField 2 (3*t)
  let _ : Fintype K:=Fintype.ofFinite _
  let P:=goldProjectivePolynomial K t
  have hc : Fintype.card K=2^(3*t) := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 (3*t) (by omega)
  have hf : P ∣ X^(Fintype.card K)-X:=by rw [hc];exact gold_projective_factor t
  have hset : {x : K | (x^(2^t)+1)*x=1}={x : K | P.eval x=0} := by
    ext x
    change (x^(2^t)+1)*x=1 ↔ P.eval x=0
    have e : P.eval x=(x^(2^t)+1)*x+1 := by
      simp only [P,goldProjectivePolynomial,eval_add,eval_pow,eval_X,eval_one,pow_succ,add_mul,one_mul,add_assoc]
    rw [e,CharTwo.add_eq_zero]
  rw [hset,finite_field_factor_root_count P hf,gold_projective_natDegree]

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

theorem negative_gold_unit_fiber_spectrum {n d k : ℕ} (hn : 0 < n) (he : Even n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (hM : 2^n-1∣d+(2^k+1)) :
    (differenceFiber d (1:GaloisField 2 n) 1).ncard =
      if 3*Nat.gcd n k∣n then 2*2^(Nat.gcd n k)+2 else 4 := by
  let t:=Nat.gcd n k
  have ht : 0 < t:=Nat.gcd_pos_of_pos_left k hn
  have het:=even_gcd_for_negative_gold_unit he hM hu
  split_ifs with h
  · exact negative_gold_general_cubic_fiber ht het hn h (gcd_three_step_divisibility n k)
      (cubic_index_two_nonzero_residues hn h) hd hM
  · have hg : Nat.gcd n (3*k)=t := by
      rcases gcd_three_step_cases (k:=k) hn with a|b
      · exact a
      · exact (h (b ▸ Nat.gcd_dvd_left n (3*k))).elim
    have h3 : d%3≠0 := by
      intro e
      have H:=Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero e) (three_dvd_mersenne_of_even he)
      rw [hu.gcd_eq_one] at H
      exact (by decide : ¬3∣1) H
    apply negative_gold_complete_one_fiber_noncubic hn.ne' he hd h3 hM
    rw [hg]
    exact Nat.gcd_dvd_right _ _

end

end MathFleet.W23.A401119
