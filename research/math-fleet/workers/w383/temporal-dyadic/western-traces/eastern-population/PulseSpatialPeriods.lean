prelude
import Init.Omega
import Init.Data.Int.Pow
import PulseOrbitDiagonals

namespace Rule30PulsePeriods
open Rule30PulseDiagonals (front recurrence first_row leading)
open Rule30CheckerPulse (checker)

def Period (f : Nat → Bool) (p : Nat) := ∀ j, f (j+p)=f j

private theorem advance : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide

private theorem xor_cancel : ∀ a b c : Bool, (a ^^ b)=(b ^^ c) → a=c := by decide

theorem shift_difference (f : Nat → Bool) (p : Nat)
    (h : ∀ j, (f (j+p+1) ^^ f (j+p))=(f (j+1) ^^ f j))
    (j : Nat) : (f (j+p) ^^ f j)=(f p ^^ f 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+p=j+p+1 by omega]
    exact (advance _ _ _ _ (h j)).trans ih

theorem integral_doubles (f : Nat → Bool) (p : Nat)
    (h : ∀ j, (f (j+p+1) ^^ f (j+p))=(f (j+1) ^^ f j)) : Period f (p+p) := by
  intro j
  have first := shift_difference f p h j
  have second := shift_difference f p h (j+p)
  rw [←Nat.add_assoc]
  exact xor_cancel _ _ _ (second.trans first.symm)

theorem period_double {f : Nat → Bool} {p : Nat} (h : Period f p) : Period f (p+p) := by
  intro j
  rw [←Nat.add_assoc,h,h]

private theorem checker_even (j p : Nat) (even : p%2=0) :
    checker ((j+p:Nat):Int)=checker (j:Int) := by
  unfold checker
  have same : ((j+p:Nat):Int)%2 = (j:Int)%2 := by omega
  rw [same]

private theorem power_succ (n : Nat) : 2^(n+1) = 2^n+2^n := by
  rw [Nat.pow_succ]
  omega

/-- An explicit common dyadic period, including both parities, for all first r+1 diagonals.
The assertion uses the autonomous Rule 30 perturbation, with no external boundary words. -/
theorem joint_upper (r i : Nat) (hi : i≤r) :
    Period (fun j=>front j i) (2^(r+1)) := by
  induction r generalizing i with
  | zero =>
    have e : i=0 := by omega
    subst i
    intro j
    change front (j+2) 0=front j 0
    rw [leading,leading]
  | succ r ih =>
    let p := 2^(r+1)
    have even : p%2=0 := by
      dsimp [p]
      rw [power_succ]
      omega
    have total : 2^(r+1+1)=p+p := power_succ (r+1)
    rw [total]
    by_cases old : i ≤ r
    · exact period_double (ih i old)
    · have e : i=r+1 := by omega
      subst i
      apply integral_doubles
      intro j
      cases r with
      | zero =>
        rw [first_row,first_row,show j+p+1=j+1+p by omega,checker_even (j+1) p even]
      | succ r =>
        have early := ih r (by omega)
        have recent := ih (r+1) (by omega)
        change (front (j+p+1) (r+2) ^^ front (j+p) (r+2)) = _
        rw [recurrence,recurrence,show j+p+1=j+1+p by omega,show j+p+2=j+2+p by omega,
          checker_even (j+1) p even]
        rw [show front (j+1+p) (r+1)=front (j+1) (r+1) from recent (j+1),
          show front (j+2+p) r=front (j+2) r from early (j+2)]

end Rule30PulsePeriods
#print axioms Rule30PulsePeriods.shift_difference
#print axioms Rule30PulsePeriods.integral_doubles
#print axioms Rule30PulsePeriods.joint_upper
