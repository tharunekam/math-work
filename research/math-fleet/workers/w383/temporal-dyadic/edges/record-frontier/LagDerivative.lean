prelude
import Init.Omega

namespace Rule30LagDerivative

def delta (R : Nat → Nat → Bool) (p j t : Nat) := R j (t+p) ^^ R j t

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity f n ^^ f n

private theorem algebra (a b c u : Bool) :
    ((u ^^ ((!b) || a)) ^^ (c ^^ (b || a)))=((u ^^ c) ^^ !a) := by
  cases a <;> cases b <;> cases c <;> cases u <;> rfl

/-- At a lag frontier the next-coordinate difference changes precisely on white
phases of the last still-periodic coordinate. -/
theorem next (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t : Nat) :
    delta R p (j+2) (t+1)=(delta R p (j+2) t ^^ !R j t) := by
  unfold delta
  rw [show t+1+p=t+p+1 by omega,rule,rule,anti,per,algebra]

theorem accumulate (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t k : Nat) :
    delta R p (j+2) (t+k)=(delta R p (j+2) t ^^ parity (fun i=> !R j (t+i)) k) := by
  induction k with
  | zero => simp [parity]
  | succ k ih =>
    rw [show t+(k+1)=t+k+1 by omega,next R rule p j anti per,ih,parity,Bool.xor_assoc]

private theorem cancel (a b c d : Bool) (h : (a ^^ b)=((b ^^ c) ^^ d)) :
    (a ^^ c)=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

/-- The full lag-2p difference of the next coordinate is the parity of the number
of whites in the p-step period of its second predecessor. -/
theorem doubled (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t : Nat) :
    delta R (2*p) (j+2) t=parity (fun i=> !R j (t+i)) p := by
  have h:=accumulate R rule p j anti per t p
  unfold delta at h ⊢
  rw [show t+2*p=t+p+p by omega]
  exact cancel _ _ _ _ h

end Rule30LagDerivative
#print axioms Rule30LagDerivative.next
#print axioms Rule30LagDerivative.accumulate
#print axioms Rule30LagDerivative.doubled
