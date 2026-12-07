prelude
import SecondFrontier

namespace Rule30FourCharge
open Rule30LagDerivative (delta parity)
open Rule30SecondFrontier (charge)

private theorem pair_charge (b u : Bool) : charge true b (!b) u = !u := by
  cases b <;> cases u <;> rfl

private theorem cancel (x u a : Bool) :
    ((x ^^ !u) ^^ !(u ^^ !a))=(x ^^ !a) := by
  cases x <;> cases u <;> cases a <;> rfl

/-- Two black samples, two ticks apart, collapse the four-tick change of the
second successor's lag difference to one intermediate predecessor sample. -/
theorem four (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j t : Nat) (anti : ∀s,R (j+2) (s+p)= !R (j+2) s)
    (per : ∀s,R (j+1) (s+p)=R (j+1) s)
    (a0 : R (j+1) t=true) (a2 : R (j+1) (t+2)=true) :
    delta R p (j+4) (t+4)=(delta R p (j+4) t ^^ !R (j+1) (t+1)) := by
  have b0 : R (j+2) (t+1)= !R (j+2) t := by rw [rule,a0] <;> simp
  have b2 : R (j+2) ((t+2)+1)= !R (j+2) (t+2) := by rw [rule,a2] <;> simp
  have u2 : delta R p (j+3) (t+2)=(delta R p (j+3) t ^^ !R (j+1) (t+1)) := by
    rw [Rule30LagDerivative.next R rule p (j+1) anti per (t+1),
        Rule30LagDerivative.next R rule p (j+1) anti per t,a0]
    simp
  rw [Rule30SecondFrontier.pair R rule p (j+1) anti per (t+2),
      Rule30SecondFrontier.pair R rule p (j+1) anti per t,
      b2,b0,a2,a0,pair_charge,pair_charge,u2,cancel]

private theorem endpoint (a b c d : Bool) (h : (a ^^ b)=((b ^^ c) ^^ d)) :
    (a ^^ c)=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

/-- On a lag divisible by four, under an alternating set of black samples,
the second following decision reads just one residue class of the A column. -/
theorem doubled (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (p j m t : Nat) (hm : p=4*m) (anti : ∀s,R (j+2) (s+p)= !R (j+2) s)
    (per : ∀s,R (j+1) (s+p)=R (j+1) s)
    (black : ∀i,i<2*m → R (j+1) (t+2*i)=true) :
    delta R (2*p) (j+4) t=parity (fun i=> !R (j+1) (t+4*i+1)) m := by
  have accumulate (k : Nat) (bound : k≤m) :
      delta R p (j+4) (t+4*k)=(delta R p (j+4) t ^^
        parity (fun i=> !R (j+1) (t+4*i+1)) k) := by
    induction k with
    | zero => simp [parity]
    | succ k ih =>
      have x0:=black (2*k) (by omega)
      have x2:=black (2*k+1) (by omega)
      rw [show t+2*(2*k)=t+4*k by omega] at x0
      rw [show t+2*(2*k+1)=t+4*k+2 by omega] at x2
      rw [show t+4*(k+1)=t+4*k+4 by omega,
        four R rule p j (t+4*k) anti per x0 x2,ih (by omega),parity,Bool.xor_assoc]
  have h:=accumulate m (Nat.le_refl _)
  rw [←hm] at h
  unfold delta at h ⊢
  rw [show t+2*p=t+p+p by omega]
  exact endpoint _ _ _ _ h

end Rule30FourCharge
#print axioms Rule30FourCharge.four
#print axioms Rule30FourCharge.doubled
