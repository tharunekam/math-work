import SemanticRowsTypeGuardB3e8
import H3SemanticTailB3e8

/-!
Conditional composition only. Both complete original row-table premises remain
explicit. This module supplies no row closure and declares no OMA.solution.
Session: sess-20261214-0606-b3e8.
-/

namespace E1052H3B3e8.GlueTypeGuard

theorem exact_registered_contract :
    _root_.WitegRejectedCover.RowsClosed →
    _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=
  @_root_.WitegRejectedCover.registered_of_rows

set_option maxRecDepth 100000 in
theorem registered_of_semantic_blocks
    (ordinary : _root_.E1052H3B3e8.IndexedRows.Block
      (fun i => (_root_.WitegForest.searchMode
        (_root_.E1052H3B3e8.IndexedRows.entry _root_.WitegRejectedCover.ordinaryRows i) 53
        _root_.WitegForest.Mode.ordinary).unresolved = 0)
      0 _root_.WitegRejectedCover.ordinaryRows.length)
    (sixHoles : _root_.E1052H3B3e8.IndexedRows.Block
      (fun i => (_root_.WitegForest.searchMode
        (_root_.E1052H3B3e8.IndexedRows.entry _root_.WitegRejectedCover.sixHoleRows i) 53
        _root_.WitegForest.Mode.sixHoles).unresolved = 0)
      0 _root_.WitegRejectedCover.sixHoleRows.length) :
    _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 :=
  exact_registered_contract
    (_root_.E1052H3B3e8.TypeGuard.exact_semantic_contract ordinary sixHoles)

end E1052H3B3e8.GlueTypeGuard

#print axioms E1052H3B3e8.GlueTypeGuard.exact_registered_contract
#print axioms E1052H3B3e8.GlueTypeGuard.registered_of_semantic_blocks
