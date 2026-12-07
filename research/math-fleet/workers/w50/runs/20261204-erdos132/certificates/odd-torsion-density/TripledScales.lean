import Mathlib

namespace Erdos132.TripledScales

open Polynomial
open scoped Polynomial Classical

theorem chord {K : Type*} [Field K] (σ : K→+*K) {u : K} (un : u≠0) (act : σ u=u^3) :
    σ (2-(u+u⁻¹))=(2-(u+u⁻¹))*(3-(2-(u+u⁻¹)))^2 := by
  rw [map_sub,map_ofNat,map_add,map_inv₀,act]
  field_simp [un] <;> ring

theorem two {K : Type*} [Field K] [CharZero K] (σ : K→+*K) {s : K} (sn : s≠0) (nonid : s≠1)
    (S : Finset K) (hits : ∀a∈S,a≠0 ∧ σ a=a*(3-a)^2 ∧ σ (s*a)=s*a*(3-s*a)^2) :
    S.card≤2 := by
  classical
  let P : K[X] := C (9*(σ s-s))+C (6*(s^2-σ s))*Polynomial.X+C (σ s-s^3)*Polynomial.X^2
  have ne : P≠0 := by
    intro zero
    have h0 := congrArg (fun p : K[X] => p.coeff 0) zero
    have h1 := congrArg (fun p : K[X] => p.coeff 1) zero
    have a : 9*(σ s-s)=0 := by simpa [P,coeff_X_pow] using h0
    have b : 6*(s^2-σ s)=0 := by simpa [P,coeff_X_pow] using h1
    have fixed : σ s=s := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (by norm_num))
    rw [fixed] at b
    have fact : s*(s-1)=0 := by linear_combination b/6
    exact nonid (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left sn))
  have roots (a : K) (ha : a∈S) : P.eval a=0 := by
    obtain ⟨nz,action,scaled⟩ := hits a ha
    rw [map_mul,action] at scaled
    have f : a*((σ s)*(3-a)^2-s*(3-s*a)^2)=0 := by linear_combination scaled
    have g := (mul_eq_zero.mp f).resolve_left nz
    simp only [P,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination g
  have degree : P.natDegree≤2 := by dsimp [P];compute_degree
  by_contra! bad
  exact ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S roots (by omega))

#print axioms chord
#print axioms two

end Erdos132.TripledScales