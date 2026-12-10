import CanonicalNumeric

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem canonical_row_count : OMA.E107ReachCNF.rowCountView = 26849 := by
  decide +kernel

#print axioms canonical_row_count
