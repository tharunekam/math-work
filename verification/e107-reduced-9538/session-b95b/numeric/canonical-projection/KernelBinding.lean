import CanonicalNumeric
import PackedRows

/-! Exact computational bridge; no geometric claim is asserted by this module. -/
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem packed_masks_eq_canonical_selectedBase :
    (List.range 9538).map (fun i =>
      OMA.E107TraceSolver.maskClauseView (E107PackedRawB95b.rawRow i)) =
    OMA.E107CompactProof.selectedBaseView.toList := by
  decide +kernel

#print axioms packed_masks_eq_canonical_selectedBase
