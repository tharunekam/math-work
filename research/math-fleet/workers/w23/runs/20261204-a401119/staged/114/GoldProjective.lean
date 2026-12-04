import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ProjectiveRoots
import FleetResearch.W23.A401119.ProjectiveArithmetic
import FleetResearch.W23.A401119.ProjectiveDivisibility
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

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
