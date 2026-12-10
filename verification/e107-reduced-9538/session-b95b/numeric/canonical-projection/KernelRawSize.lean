import CanonicalNumeric

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem canonical_selected_raw_size :
    OMA.E107CompactProof.selectedRawView.size = 9538 := by
  decide +kernel

#print axioms canonical_selected_raw_size
