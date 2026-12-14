import Row841ScalarGuards

/- Conditional endpoint typing only. This does not supply the frontier chain. -/

namespace E1052Session9a73.Row841.Diagnostics

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

theorem residual_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root path000 path120 initialCode
    (codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code h

end E1052Session9a73.Row841.Diagnostics

#print axioms E1052Session9a73.Row841.Diagnostics.residual_of_complete_frontier
