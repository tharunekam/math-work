import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77TraceConvex

open Finset

private theorem secants (a n t : ℕ) :
    n*a.choose t+a.choose (t+1)≤(a+n).choose (t+1) ∧
    (a+n).choose (t+1)≤n*(a+n).choose t+a.choose (t+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lo := Nat.choose_le_choose t (show a≤a+n by omega)
    have up := Nat.choose_le_choose t (show a+n≤a+n+1 by omega)
    have mup := Nat.mul_le_mul_left n up
    rw [show a+(n+1)=a+n+1 by omega,Nat.choose_succ_succ',Nat.succ_mul,Nat.succ_mul]
    constructor <;> omega

/-- A discrete supporting line for every binomial coefficient. -/
theorem tangent (d x s : ℕ) :
    d.choose (s+1)+x*d.choose s≤x.choose (s+1)+d*d.choose s := by
  by_cases up : d≤x
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le up
    have a := (secants d n s).1
    rw [Nat.add_mul]
    omega
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show x≤d by omega)
    have a := (secants x n s).2
    rw [Nat.add_mul]
    omega

/-- The integer lower mean bound transfers to every factorial moment. -/
theorem choose_at_mean {P : Type*} (X : Finset P) (v : P → ℕ) (d r : ℕ)
    (mean : X.card*d≤∑ x∈X,v x) : X.card*d.choose r≤∑ x∈X,(v x).choose r := by
  classical
  cases r with
  | zero => simp
  | succ s =>
    let B := d.choose s
    have per (x : P) (_ : x∈X) : d.choose (s+1)+v x*B≤(v x).choose (s+1)+d*B :=
      tangent d (v x) s
    have sum := Finset.sum_le_sum per
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
    rw [← Finset.sum_mul] at sum
    have scaled := Nat.mul_le_mul_right B mean
    rw [Nat.mul_assoc] at scaled
    omega

/-- The exact affine moment keeps the remainder of the integer mean. -/
theorem affine_sum {P : Type*} (X : Finset P) (v : P → ℕ) (d s : ℕ) :
    X.card*d.choose (s+1)+(∑ x∈X,v x)*d.choose s≤
      (∑ x∈X,(v x).choose (s+1))+(X.card*d)*d.choose s := by
  classical
  have h := Finset.sum_le_sum (fun (x : P) (_ : x∈X) => tangent d (v x) s)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  rw [← Finset.sum_mul] at h
  rwa [Nat.mul_assoc]

end Erdos77TraceConvex

#print axioms Erdos77TraceConvex.tangent
#print axioms Erdos77TraceConvex.choose_at_mean

#print axioms Erdos77TraceConvex.affine_sum
