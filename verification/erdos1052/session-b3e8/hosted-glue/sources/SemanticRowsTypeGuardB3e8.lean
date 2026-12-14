import IndexedRowsB3e8

set_option maxRecDepth 100000

namespace E1052H3B3e8.TypeGuard

theorem original_table_sizes :
    WitegRejectedCover.ordinaryRows.length = 849 ∧
    WitegRejectedCover.sixHoleRows.length = 73 :=
  WitegRejectedCover.row_counts

/-- Explicitly expand the contract so coverage of every original row is visible. -/
theorem exact_semantic_contract
    (ordinary : IndexedRows.Block
      (fun i => (WitegForest.searchMode
        (IndexedRows.entry WitegRejectedCover.ordinaryRows i) 53
        WitegForest.Mode.ordinary).unresolved = 0)
      0 WitegRejectedCover.ordinaryRows.length)
    (sixHoles : IndexedRows.Block
      (fun i => (WitegForest.searchMode
        (IndexedRows.entry WitegRejectedCover.sixHoleRows i) 53
        WitegForest.Mode.sixHoles).unresolved = 0)
      0 WitegRejectedCover.sixHoleRows.length) :
    (∀ w ∈ WitegRejectedCover.ordinaryRows,
      (WitegForest.searchMode w 53 WitegForest.Mode.ordinary).unresolved = 0) ∧
    (∀ w ∈ WitegRejectedCover.sixHoleRows,
      (WitegForest.searchMode w 53 WitegForest.Mode.sixHoles).unresolved = 0) :=
  IndexedRows.rowsClosed_of_semantic_blocks ordinary sixHoles

end E1052H3B3e8.TypeGuard

#print axioms E1052H3B3e8.TypeGuard.original_table_sizes
#print axioms E1052H3B3e8.TypeGuard.exact_semantic_contract
