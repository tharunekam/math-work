module
prelude
public import BoseFourPointIdentity
public import Init.Grind.Ring.Basic

@[expose] public section
namespace Erdos41.BosePolynomialEvaluation

open Lean.Grind
open BoseFourPointIdentity
attribute [local instance] Ring.intCast Semiring.natCast

universe u
variable {K : Type u} [CommRing K]

def atPoint (z : K) : Poly → K
  | [] => 0
  | a::p => (a : K) + z * atPoint z p

theorem at_add (z : K) (p q : Poly) :
    atPoint z (add p q)=atPoint z p+atPoint z q := by
  induction p generalizing q with
  | nil => simp [add,atPoint,AddCommMonoid.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add,atPoint,Semiring.add_zero]
    | cons b q =>
      simp only [add,atPoint,Ring.intCast_add,ih]
      grind

theorem at_neg (z : K) (p : Poly) : atPoint z (neg p) = -atPoint z p := by
  induction p with
  | nil => simp [neg,atPoint,AddCommGroup.neg_zero]
  | cons a p ih =>
    change (↑(-a):K)+z*atPoint z (neg p)= -((a:K)+z*atPoint z p)
    rw [Ring.intCast_neg,ih]
    grind

theorem at_sub (z : K) (p q : Poly) :
    atPoint z (sub p q)=atPoint z p-atPoint z q := by
  rw [sub,at_add,at_neg,Ring.sub_eq_add_neg]

private theorem scalar (z : K) (a : Int) (p : Poly) :
    atPoint z (p.map (fun t=>a*t))=(a:K)*atPoint z p := by
  induction p with
  | nil => simp [atPoint,Semiring.mul_zero]
  | cons b p ih =>
    simp only [List.map_cons,atPoint,Ring.intCast_mul,ih]
    grind

theorem at_mul (z : K) (p q : Poly) :
    atPoint z (mul p q)=atPoint z p*atPoint z q := by
  induction p with
  | nil => simp [mul,atPoint,Semiring.zero_mul]
  | cons a p ih =>
    change atPoint z (add (q.map (fun t=>a*t)) (0::mul p q))=_
    rw [at_add,scalar]
    simp only [atPoint,Ring.intCast_zero,AddCommMonoid.zero_add,ih]
    grind

theorem at_power (z : K) (p : Poly) (n : Nat) :
    atPoint z (power p n)=(atPoint z p)^n := by
  induction n with
  | zero => simp [power,atPoint,Ring.intCast_one,Semiring.mul_zero,Semiring.add_zero,Semiring.pow_zero]
  | succ n ih => rw [power,at_mul,ih,Semiring.pow_succ,CommSemiring.mul_comm]

private theorem trailing (z : K) (p q : Poly) :
    atPoint z (p++q)=atPoint z p+z^p.length*atPoint z q := by
  induction p with
  | nil => simp [atPoint,Semiring.pow_zero,Semiring.one_mul,AddCommMonoid.zero_add]
  | cons a p ih =>
    simp only [List.cons_append,List.length_cons,atPoint,ih,Semiring.pow_succ]
    grind

private theorem drop (z : K) (p : Poly) :
    atPoint z ((p.dropWhile (fun x=>x==0)).reverse)=atPoint z p.reverse := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a=0
    · subst a
      simpa [List.dropWhile,List.reverse_cons,trailing,atPoint,Ring.intCast_zero,
        Semiring.mul_zero,Semiring.add_zero] using ih
    · simp [List.dropWhile,beq_false_of_ne h]

theorem at_normalize (z : K) (p : Poly) :
    atPoint z (normalize p)=atPoint z p := by
  simpa [normalize] using drop z p.reverse

end Erdos41.BosePolynomialEvaluation
#print axioms Erdos41.BosePolynomialEvaluation.at_normalize
#print axioms Erdos41.BosePolynomialEvaluation.at_mul
