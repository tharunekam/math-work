import AllProgramCore

namespace Cage70.Checker

/-- Combine checked successors through a separately checked transition.
Arbitrary fuel lets transition elaboration stop at the children. -/
theorem programAt_of_step {fuel : Nat} {state yesState noState : InputState}
    (step : programAt (fuel + 1) state =
      (programAt fuel yesState && programAt fuel noState))
    (yes : programAt fuel yesState = true)
    (no : programAt fuel noState = true) :
    programAt (fuel + 1) state = true := by
  simpa only [yes, no, Bool.and_self] using step

end Cage70.Checker

#print axioms Cage70.Checker.programAt_of_step
