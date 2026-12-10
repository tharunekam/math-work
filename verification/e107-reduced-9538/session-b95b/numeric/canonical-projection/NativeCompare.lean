import CanonicalNumeric
import PackedRows

/-! Native diagnostics only: this executable produces no proof theorem. -/
open OMA.E107CompactProof OMA.E107TraceSolver

def main : IO Unit := do
  let r := selectedRawView
  let b := selectedBaseView
  let packed := (List.range 9538).map E107PackedRawB95b.rawRow
  let masks := packed.map maskClauseView
  IO.println s!"canonical_raw_size={r.size} canonical_base_size={b.size}"
  IO.println s!"packed_raw_equals_canonical={decide (packed = r.toList)}"
  IO.println s!"packed_masks_equal_canonical={decide (masks = b.toList)}"
