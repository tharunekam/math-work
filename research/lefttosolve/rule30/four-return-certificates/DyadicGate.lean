prelude
import DrivenPascal
import Init.Data.Int.Pow

namespace Rule30DyadicGate

open Rule30Pascal (pascal)
open Rule30Character (Signal Row trajectory)
open Rule30Driven (supportDerivative)
local infixl:65 " ⊻ " => Bool.xor

private theorem two_tick (a b c : Bool) : (a ⊻ b) ⊻ (b ⊻ c) = a ⊻ c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem zero_col (n : Nat) : pascal n 0 = true := by cases n <;> rfl

private theorem two_tick_pascal (n k : Nat) : pascal (n+2) (k+2) = pascal n (k+2) ⊻ pascal n k :=
  two_tick _ _ _

private theorem one_col (n : Nat) : pascal (n+2) 1 = pascal n 1 := by
  change (pascal n 1 ⊻ pascal n 0) ⊻ true = pascal n 1
  rw [zero_col]
  cases pascal n 1 <;> rfl

theorem pascal_double (n : Nat) : ∀ k,
    pascal (2*n) (2*k) = pascal n k ∧ pascal (2*n) (2*k+1) = false := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      rw [show 2*(k+1)=2*k+2 by omega]
      exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro k
    rw [show 2*(n+1)=2*n+2 by omega]
    cases k with
    | zero => exact ⟨by rw [zero_col,zero_col], (one_col (2*n)).trans (ih 0).2⟩
    | succ k =>
      rw [show 2*(k+1)=2*k+2 by omega]
      constructor
      · rw [two_tick_pascal]
        have h := (ih (k+1)).1
        rw [show 2*(k+1)=2*k+2 by omega] at h
        rw [h,(ih k).1]
        rfl
      · rw [show 2*k+2+1=(2*k+1)+2 by omega,two_tick_pascal]
        have h := (ih (k+1)).2
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega] at h
        rw [h,(ih k).2]
        rfl

theorem zero_inside_dyadic_multiple (r n k : Nat) (hp : 0<k) (hs : k<2^r) :
    pascal (2^r*n) k = false := by
  induction r generalizing k with
  | zero => simp at hs; omega
  | succ r ih =>
    have eq : 2^(r+1)*n = 2*(2^r*n) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_assoc]
    rw [eq]
    by_cases even : k%2=0
    · have hk : k=2*(k/2) := by omega
      have hh : k/2<2^r := by rw [Nat.pow_succ] at hs; omega
      rw [hk,(pascal_double _ _).1]
      exact ih (k/2) (by omega) hh
    · have hk : k=2*(k/2)+1 := by omega
      rw [hk]
      exact (pascal_double _ _).2

theorem driven_dyadic_gate (r n j k : Nat) (hp : 0<k) (hs : k<2^r)
    (p q : Signal) (a : Row) :
    supportDerivative j k (fun x => trajectory p q x (2^r*n) (j+2*k)) a = false :=
  (Rule30Driven.pascal_of_driven_strip p q _ _ _ _).trans
    (zero_inside_dyadic_multiple r n k hp hs)

#print axioms pascal_double
#print axioms zero_inside_dyadic_multiple
#print axioms driven_dyadic_gate

end Rule30DyadicGate
