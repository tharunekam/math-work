module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row2 (t : Fin 15) : proper 2 t.val := (by decide +kernel : ∀ x : Fin 15, proper 2 x.val) t
theorem row3 (t : Fin 15) : proper 3 t.val := (by decide +kernel : ∀ x : Fin 15, proper 3 x.val) t
end A154258.SegmentedPrimeCover.Sharp
