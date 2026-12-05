import F6OriginalModel
import F6AllTerminalUnits

namespace Green17Bridge.FrontierSix

open Green17FastPropagation.F6.Hinted.FrontierSixTerminalUnits

theorem blockedByTerminalUnit (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    {g : List (Nat × Bool)} (selected : g ∈ terminalGuards) (matches : MatchesCube f g) : False :=
  allFortyFour g selected f (original_model f hs) matches

#print axioms blockedByTerminalUnit

end Green17Bridge.FrontierSix

