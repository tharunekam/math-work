import Row841ResidualTyping

/- Conditional typing diagnostic. The complete-frontier premise is explicit;
   this file provides no accepted row until that premise is separately proved. -/

namespace E1052Session9a73.Row841.Diagnostics

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

set_option profiler true in
theorem accepted_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    test .sixHoles 10321 cell = true := by
  have result := residual_of_complete_frontier h
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

theorem closed_of_complete_frontier
    (h : R path000 (codeAt 0) = R path120 (codeAt 3837)) :
    (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell (accepted_of_complete_frontier h)

end E1052Session9a73.Row841.Diagnostics

#print axioms E1052Session9a73.Row841.Diagnostics.accepted_of_complete_frontier
#print axioms E1052Session9a73.Row841.Diagnostics.closed_of_complete_frontier
