module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row8 (t : Fin 15) : proper 8 t.val := (by decide +kernel : ∀ x : Fin 15, proper 8 x.val) t
theorem row9 (t : Fin 15) : proper 9 t.val := (by decide +kernel : ∀ x : Fin 15, proper 9 x.val) t
end A154258.SegmentedPrimeCover.Sharp
