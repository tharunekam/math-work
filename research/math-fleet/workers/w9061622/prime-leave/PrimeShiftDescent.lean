module

public import PrimeShift
public import PrimeModularSquareRoot

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators
open Matrix

variable {p : ℕ} [prime : Fact p.Prime]

def ShiftInvariant (M : Matrix (ZMod p) (ZMod p) (ZMod p)) : Prop :=
  ∀ i j t, M (i+t) (j+t)=M i j

private theorem invariant_product (A B : Matrix (ZMod p) (ZMod p) (ZMod p))
    (a : ShiftInvariant A) (b : ShiftInvariant B) : ShiftInvariant (A*B) := by
  intro i j t
  simp only [Matrix.mul_apply]
  let translate : ZMod p ≃ ZMod p :=
    ⟨(· + t),(· - t),fun x => add_sub_cancel_right x t,fun x => sub_add_cancel x t⟩
  have perm := translate.sum_comp (fun v => A (i+t) v*B v (j+t))
  change (∑ v,A (i+t) (v+t)*B (v+t) (j+t))=_ at perm
  rw [←perm]
  exact Finset.sum_congr rfl (fun v _ => by rw [a,b])

private theorem invariant_power (M : Matrix (ZMod p) (ZMod p) (ZMod p))
    (invariant : ShiftInvariant M) (a : ℕ) : ShiftInvariant (M^a) := by
  induction a with
  | zero =>
    rw [pow_zero]
    intro i j t
    simp [Matrix.one_apply]
  | succ a ih => rw [pow_succ]; exact invariant_product _ _ ih invariant

/-- The actual simultaneous-translation symmetry of A² descends to A in
odd prime dimension when A is symmetric, regular, traceless, and has nonzero degree. -/
theorem prime_square_shift_descends (A : Matrix (ZMod p) (ZMod p) (ZMod p))
    (odd : p≠2) (k : ZMod p) (nonzero : k≠0) (diagTrace : A.trace=0)
    (symmetry : ∀ i j,A i j=A j i) (regular : ∀ i,∑ j,A i j=k)
    (invariant : ShiftInvariant (A^2)) : ShiftInvariant A := by
  classical
  let one : ZMod p→ZMod p := fun _ => 1
  have pos : one≠0 := by
    intro eq
    have falseAt := congrFun eq 0
    simp [one] at falseAt
  have eigen : A *ᵥ one=k • one := by
    funext i
    change (∑ j,A i j*1)=k*1
    simpa using regular i
  have col (i : ZMod p) : ∑ j,A j i=k := by
    rw [Finset.sum_congr rfl (fun j _ => symmetry j i),regular]
  have first : (∑ t,(A^2) t 0)=k*k := by
    simp only [pow_two,Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j,(∑ t,A t j)*A j 0 := by simp only [Finset.sum_mul]
      _ = _ := by simp only [col,←Finset.mul_sum]
  have sq := shift_invariant_power (A^2) invariant
  rw [first] at sq
  have ap := matrix_prime_power_scalar (ZMod.card p) odd A k nonzero diagTrace sq pos eigen
  have exponent : 2*((p+1)/2)=p+1 := by have h := prime.out.eq_two_or_odd; omega
  have root : (A^2)^((p+1)/2)=k • A := by
    rw [←pow_mul,exponent,pow_succ,ap,smul_mul_assoc,one_mul]
  have restored := invariant_power _ invariant ((p+1)/2)
  rw [root] at restored
  intro i j t
  have eq := restored i j t
  change k*A (i+t) (j+t)=k*A i j at eq
  exact mul_left_cancel₀ nonzero eq

#print axioms prime_square_shift_descends

end Erdos552.PrimeOrder
