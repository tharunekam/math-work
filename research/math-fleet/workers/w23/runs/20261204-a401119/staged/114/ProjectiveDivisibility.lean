import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ProjectiveRoots
import FleetResearch.W23.A401119.ProjectiveArithmetic
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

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

end

end MathFleet.W23.A401119
