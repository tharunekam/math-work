module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row14 (t : Fin 15) : proper 14 t.val := (by decide +kernel : ∀ x : Fin 15, proper 14 x.val) t
theorem row15 (t : Fin 15) : proper 15 t.val := (by decide +kernel : ∀ x : Fin 15, proper 15 x.val) t
end A154258.SegmentedPrimeCover.Sharp
