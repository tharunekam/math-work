module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row12 (t : Fin 15) : proper 12 t.val := (by decide +kernel : ∀ x : Fin 15, proper 12 x.val) t
theorem row13 (t : Fin 15) : proper 13 t.val := (by decide +kernel : ∀ x : Fin 15, proper 13 x.val) t
end A154258.SegmentedPrimeCover.Sharp
