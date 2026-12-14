import lemmas.E1052Session9a73.Row721.Final

/- Exact original row contracts. All three types are copied from the immutable
original header; no successful diagnostic substitutes for a compiled proof. -/

namespace E1052Session9a73.Row721Audit

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem exact_original_position : sixHoleRows[53]? = some 16529 ∧
    sixHolesCells[53]? = some 0x1faffae800f7dd1ea3a30600edb47a89831dfebf7efdafac06036beabb5d5b46dd41b6bb757da8fb57475fdfded777abeb46306fd757ac01defabadbed68df5f5bebed4075eafbeefab76d755ebfed5b63b4075b46d3ebd5c10dd58fabab5f5bebd7edbd007d5df5d5da8eaeadbeddf575d6fabd7d1ebb5ef5dd7d1dd7aefbefbdfdbddfec1b37bef7fdbfef5683dad683befadbebab5b3d := by
  simpa only [E1052Session9a73.Row721.cell] using E1052Session9a73.Row721.position

theorem exact_original_test : test .sixHoles 16529 0x1faffae800f7dd1ea3a30600edb47a89831dfebf7efdafac06036beabb5d5b46dd41b6bb757da8fb57475fdfded777abeb46306fd757ac01defabadbed68df5f5bebed4075eafbeefab76d755ebfed5b63b4075b46d3ebd5c10dd58fabab5f5bebd7edbd007d5df5d5da8eaeadbeddf575d6fabd7d1ebb5ef5dd7d1dd7aefbefbdfdbddfec1b37bef7fdbfef5683dad683befadbebab5b3d = true := by
  simpa only [E1052Session9a73.Row721.cell] using E1052Session9a73.Row721.accepted

theorem exact_original_closure : (searchMode 16529 53 .sixHoles).unresolved = 0 :=
  @E1052Session9a73.Row721.closed

end E1052Session9a73.Row721Audit

#print axioms E1052Session9a73.Row721.position
#print axioms E1052Session9a73.Row721.configuration_valid
#print axioms E1052Session9a73.Row721.base_positive
#print axioms E1052Session9a73.Row721.cutoff_gt_four
#print axioms E1052Session9a73.Row721.denominator_positive
#print axioms E1052Session9a73.Row721.initial_code
#print axioms E1052Session9a73.Row721.terminal_code
#print axioms E1052Session9a73.Row721.complete_frontier
#print axioms E1052Session9a73.Row721.residual_closed
#print axioms E1052Session9a73.Row721.accepted
#print axioms E1052Session9a73.Row721.closed
#print axioms E1052Session9a73.Row721Audit.exact_original_position
#print axioms E1052Session9a73.Row721Audit.exact_original_test
#print axioms E1052Session9a73.Row721Audit.exact_original_closure
