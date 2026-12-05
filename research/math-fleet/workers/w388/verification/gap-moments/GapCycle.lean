prelude
import GapCauchy

namespace WheelMoment

def cycleFrom (first x : Nat) : List Nat → List (Nat × Nat)
  | [] => [(x,first)]
  | y :: tail => (x,y) :: cycleFrom first y tail

theorem cycle_lefts (first x : Nat) (s : List Nat) :
    lefts (cycleFrom first x s) = x::s := by
  induction s generalizing x with
  | nil => rfl
  | cons y tail ih =>
    change x :: lefts (cycleFrom first y tail) = x :: y :: tail
    rw [ih]

theorem cycle_rights (first x : Nat) (s : List Nat) :
    rights (cycleFrom first x s) = s ++ [first] := by
  induction s generalizing x with
  | nil => rfl
  | cons y tail ih =>
    change y :: rights (cycleFrom first y tail) = y :: (tail ++ [first])
    rw [ih]

theorem squares_snoc (x : Nat) (s : List Nat) :
    squares (s++[x]) = squares (x::s) := by
  induction s with
  | nil => rfl
  | cons y tail ih =>
    change y*y + squares (tail++[x]) = x*x + (y*y + squares tail)
    rw [ih]
    change y*y + (x*x+squares tail) = x*x + (y*y + squares tail)
    omega

theorem cycle_count (x : Nat) (s : List Nat) :
    (cycleFrom x x s).length = s.length+1 := by
  have h := congrArg List.length (cycle_lefts x x s)
  simpa [lefts] using h

theorem cycle_marginal_bound (x : Nat) (s : List Nat) :
    2*((x::s).sum*(x::s).sum) ≤ (s.length+1)*(squares (x::s)+edgemass (cycleFrom x x s)) := by
  have ls := cycle_lefts x x s
  have rs := cycle_rights x x s
  have h := cyclic_cauchy (cycleFrom x x s) (x::s).sum (squares (x::s))
    (congrArg List.sum ls) (by rw [rs]; simp [Nat.add_comm])
    (congrArg squares ls) (by rw [rs]; exact squares_snoc x s)
  rwa [cycle_count] at h

theorem gap_transition (r Sp x : Nat) (s : List Nat)
    (phase : (r+2)*squares (x::s)+2*edgemass (cycleFrom x x s) ≤ Sp) :
    r*((s.length+1)*squares (x::s))+4*((x::s).sum*(x::s).sum) ≤ (s.length+1)*Sp :=
  scaled_lower r (s.length+1) (squares (x::s)) (edgemass (cycleFrom x x s))
    (x::s).sum Sp phase (cycle_marginal_bound x s)

end WheelMoment

#print axioms WheelMoment.cycle_lefts
#print axioms WheelMoment.cycle_rights
#print axioms WheelMoment.squares_snoc
#print axioms WheelMoment.cycle_count
#print axioms WheelMoment.cycle_marginal_bound
#print axioms WheelMoment.gap_transition
