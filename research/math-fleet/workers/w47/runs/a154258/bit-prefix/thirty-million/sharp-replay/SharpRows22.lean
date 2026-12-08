module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row22 (t : Fin 15) : proper 22 t.val := (by decide +kernel : ∀ x : Fin 15, proper 22 x.val) t
theorem row23 (t : Fin 15) : proper 23 t.val := (by decide +kernel : ∀ x : Fin 15, proper 23 x.val) t
end A154258.SegmentedPrimeCover.Sharp
