import AbstractTrace

namespace OMA.TspRecovery

/-- A query identifies a first vertex of an optimum, possibly after reversing
the oracle's witness so that it has the saved terminal as its final vertex. -/
def RoundChoice (w : Nat → Nat → ℝ) (first : Bool) (a b : Nat) (U : List Nat)
    (i terminal : Nat) : Prop :=
  if first then ∃ suffix, PathOptimal w U (labelAt U i :: suffix) ∧ suffix.getLast?=some terminal
  else terminal=b ∧ ∃ suffix, PinnedOptimal w a b U (labelAt U i :: suffix)

def TerminalSeed (b : Nat) (U : List Nat) : Prop :=
  ∃ t : List Nat, t.Perm U ∧ t.getLast?=some b

end OMA.TspRecovery
