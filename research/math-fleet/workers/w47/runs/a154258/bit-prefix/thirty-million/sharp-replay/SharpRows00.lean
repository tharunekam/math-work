module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row0 (t : Fin 15) : proper 0 t.val := (by decide +kernel : ∀ x : Fin 15, proper 0 x.val) t
theorem row1 (t : Fin 15) : proper 1 t.val := (by decide +kernel : ∀ x : Fin 15, proper 1 x.val) t
end A154258.SegmentedPrimeCover.Sharp
