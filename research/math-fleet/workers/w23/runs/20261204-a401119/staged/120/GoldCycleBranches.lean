import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldCycleField
import FleetResearch.W23.A401119.GoldCyclePoly
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem gold_branch_translate {K : Type*} [Field K] [CharP K 2] (t : ℕ) :
    (fun x : K=>x+1) '' goldBranchA t=goldBranchB t := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ((y+1)+1)*(y+1)^(2^t)=1
    rw [CharTwo.add_cancel_right,add_pow_char_pow,one_pow,mul_comm]
    exact hy
  · intro h
    refine ⟨x+1,?_,CharTwo.add_cancel_right x 1⟩
    change ((x+1)^(2^t)+1)*(x+1)=1
    rw [add_pow_char_pow,one_pow,CharTwo.add_cancel_right,mul_comm]
    exact h

theorem gold_branches_meet {K : Type*} [Field K] [CharP K 2] {t : ℕ}
    (ht : Even t) (x : K) : x∈goldBranchA t ∩ goldBranchB t ↔ x*(x+1)=1 := by
  constructor
  · rintro ⟨ha,hb⟩
    change (x^(2^t)+1)*x=1 at ha
    change (x+1)*x^(2^t)=1 at hb
    have he : x=x^(2^t) :=by linear_combination ha-hb
    calc
      x*(x+1)=(x^(2^t)+1)*x := by rw [←he,mul_comm]
      _=1:=ha
  · intro h
    have hsq : x^2=x+1 := by
      have e:=congrArg (fun v:K=>v+x) h
      simpa only [mul_add,mul_one,add_assoc,CharTwo.add_self_eq_zero,add_zero,pow_two,add_comm 1 x] using e
    have h3 : x^3=1:=by rw [pow_succ,hsq,mul_comm];exact h
    have hmod : Nat.ModEq 3 (2^t) 1 := by
      obtain ⟨r,e⟩:=three_dvd_mersenne_of_even ht
      have hp:=Nat.two_pow_pos t
      have he : 2^t=3*r+1:=by omega
      rw [he]
      change (3*r+1)%3=1%3
      simp
    have hv : x^(2^t)=x := by simpa only [pow_one] using pow_eq_pow_of_modEq hmod h3
    constructor <;> change _=1 <;> rw [hv,mul_comm] <;> exact h

theorem finite_field_factor_root_count {K : Type*} [Field K] [Fintype K] (P : K[X])
    (hP : P ∣ X^(Fintype.card K)-X) : Set.ncard {x : K | P.eval x=0}=P.natDegree := by
  rw [finite_field_exact_root_count]
  let A : K[X]:=X^(Fintype.card K)-X
  let G:=EuclideanDomain.gcd A P
  have ha : A≠0:=FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hp : P≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hP))
  have hga : G∣A:=EuclideanDomain.gcd_dvd_left A P
  have hg : G≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hga))
  exact le_antisymm (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right A P) hp)
    (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hP (dvd_refl P)) hg)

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

end

end MathFleet.W23.A401119
