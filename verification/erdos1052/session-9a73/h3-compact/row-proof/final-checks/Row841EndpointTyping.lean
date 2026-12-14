import Row841ScalarGuards

/- This conditional diagnostic checks only the final interface and theorem
   types. It is not the unconditional row theorem and supplies no segments. -/

namespace E1052Session9a73.Row841.Diagnostics

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

theorem residual_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 := by
  simpa only [R, path000, path120, initial_code, terminal_code,
    frontierResidual_initial, frontierResidual_terminal] using h

theorem accepted_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    test .sixHoles 10321 cell = true :=
  test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive (residual_of_complete_frontier h)

theorem closed_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell (accepted_of_complete_frontier h)

end E1052Session9a73.Row841.Diagnostics

#print axioms E1052Session9a73.Row841.Diagnostics.residual_of_complete_frontier
#print axioms E1052Session9a73.Row841.Diagnostics.accepted_of_complete_frontier
#print axioms E1052Session9a73.Row841.Diagnostics.closed_of_complete_frontier
