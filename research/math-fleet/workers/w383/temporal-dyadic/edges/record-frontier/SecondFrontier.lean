prelude
import LagDerivative

namespace Rule30SecondFrontier

open Rule30LagDerivative (delta parity)

private theorem second_algebra (b c d C D : Bool) :
    ((D ^^ ((!b) || C)) ^^ (d ^^ (b || c))) =
      ((D ^^ d) ^^ ((!c) ^^ (b && (C ^^ c)))) := by
  cases b <;> cases c <;> cases d <;> cases C <;> cases D <;> rfl

/-- At an antipodal predecessor, the second following column has this exact
first difference law at lag p. -/
theorem next (R : Nat → Nat → Bool)
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t) (t : Nat) :
    delta R p (j+3) (t+1) = (delta R p (j+3) t ^^
      ((!R (j+2) t) ^^ (R (j+1) t && delta R p (j+2) t))) := by
  unfold delta
  rw [show t+1+p=t+p+1 by omega,rule (j+1),rule (j+1),anti]
  simpa only [Bool.or_comm] using second_algebra
    (R (j+1) t) (R (j+2) t) (R (j+3) t) (R (j+2) (t+p)) (R (j+3) (t+p))

def charge (a b bNext u : Bool) : Bool :=
  ((a || b) ^^ (b && u)) ^^ (bNext && (u ^^ !a))

private theorem cancel_pair (a b bNext c u v : Bool) :
    ((v ^^ ((!c) ^^ (b && u))) ^^
      ((!(c ^^ (b || a))) ^^ (bNext && (u ^^ !a)))) =
      (v ^^ charge a b bNext u) := by
  cases a <;> cases b <;> cases bNext <;> cases c <;> cases u <;> cases v <;> rfl

/-- Over two ticks the intermediate column itself disappears from the charge. -/
theorem pair (R : Nat → Nat → Bool)
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t : Nat) :
    delta R p (j+3) (t+2) = (delta R p (j+3) t ^^
      charge (R j t) (R (j+1) t) (R (j+1) (t+1)) (delta R p (j+2) t)) := by
  rw [next R rule p j anti (t+1),next R rule p j anti t,
    Rule30LagDerivative.next R rule p j anti per,rule j t,cancel_pair]

private theorem first_phase (R : Nat → Nat → Bool)
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (j t k : Nat) : R (j+2) (t+k) =
      (R (j+2) t ^^ parity (fun i=>R (j+1) (t+i) || R j (t+i)) k) := by
  induction k with
  | zero => simp [parity]
  | succ k ih => rw [show t+(k+1)=t+k+1 by omega,rule,ih,parity,Bool.xor_assoc]

private theorem remove (a b : Bool) : ((a ^^ b) ^^ a)=b := by
  cases a <;> cases b <;> rfl

/-- The score consults only the two predecessors A and B during the first half. -/
def score (A B : Nat → Bool) (p : Nat) : Nat → Bool
  | 0 => false
  | k+1 => score A B p k ^^ charge (A (2*k)) (B (2*k)) (B (2*k+1))
      (parity (fun i=> B i || A i) p ^^ parity (fun i=> !A i) (2*k))

theorem accumulate (R : Nat → Nat → Bool)
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j : Nat) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t k : Nat) :
    delta R p (j+3) (t+2*k) = (delta R p (j+3) t ^^
      score (fun i=>R j (t+i)) (fun i=>R (j+1) (t+i)) p k) := by
  have hinit : delta R p (j+2) t =
      parity (fun i=>R (j+1) (t+i) || R j (t+i)) p := by
    unfold delta
    rw [first_phase R rule j t p,remove]
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [show t+2*(k+1)=t+2*k+2 by omega,pair R rule p j anti per,
      Rule30LagDerivative.accumulate R rule p j anti per t (2*k),
      ih,hinit,score,Bool.xor_assoc,show t+2*k+1=t+(2*k+1) by omega]

private theorem ends (a b c d : Bool) (h : (a ^^ b)=((b ^^ c) ^^ d)) :
    (a ^^ c)=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

/-- For p=2m the full lag-2p difference two columns after the frontier
is an explicit function of the p bits of A and p bits of B. -/
theorem doubled (R : Nat → Nat → Bool)
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j m : Nat) (even : p=2*m) (anti : ∀t,R (j+1) (t+p)= !R (j+1) t)
    (per : ∀t,R j (t+p)=R j t) (t : Nat) :
    delta R (2*p) (j+3) t =
      score (fun i=>R j (t+i)) (fun i=>R (j+1) (t+i)) p m := by
  have h:=accumulate R rule p j anti per t m
  rw [←even] at h
  unfold delta at h ⊢
  rw [show t+2*p=t+p+p by omega]
  exact ends _ _ _ _ h

end Rule30SecondFrontier

#print axioms Rule30SecondFrontier.next
#print axioms Rule30SecondFrontier.pair
#print axioms Rule30SecondFrontier.accumulate
#print axioms Rule30SecondFrontier.doubled
