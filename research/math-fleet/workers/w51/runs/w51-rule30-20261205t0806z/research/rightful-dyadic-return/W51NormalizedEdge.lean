import Std

namespace W51.RightfulReturn

/-- Rowland's reflected, edge-normalized coordinates. Coordinate zero is the
first black site. Every interior site of the initial row is arbitrary, including
an infinite suffix. Time is the first index of this recursive definition. -/
def evolve (q : Nat → Bool) : Nat → Nat → Bool
  | 0, 0 => true
  | 0, j+1 => q j
  | _+1, 0 => true
  | t+1, 1 => !(evolve q t 1)
  | t+1, j+2 => xor (evolve q t (j+2)) (evolve q t (j+1) || evolve q t j)

def R (q : Nat → Bool) (j t : Nat) := evolve q t j

theorem R_zero (q : Nat → Bool) (t : Nat) : R q 0 t=true := by
  cases t <;> rfl

theorem R_step (q : Nat → Bool) (j t : Nat) :
    R q (j+2) (t+1)=xor (R q (j+2) t) (R q (j+1) t || R q j t) := rfl

theorem first_period (q : Nat → Bool) (t : Nat) : R q 1 (t+2)=R q 1 t := by
  change !(!(R q 1 t))=R q 1 t
  cases R q 1 t <;> rfl

theorem second_period (q : Nat → Bool) (t : Nat) : R q 2 (t+2)=R q 2 t := by
  have flip (s : Nat) : R q 2 (s+1) = !(R q 2 s) := by
    rw [R_step q 0 s,R_zero q s,Bool.or_true]
    cases R q 2 s <;> rfl
  rw [show t+2=t+1+1 by omega,flip,flip]
  cases R q 2 t <;> rfl

#print axioms R_step
#print axioms first_period
#print axioms second_period
end W51.RightfulReturn
