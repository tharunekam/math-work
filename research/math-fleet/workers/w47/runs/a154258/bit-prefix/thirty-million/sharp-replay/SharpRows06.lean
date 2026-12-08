module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row6 (t : Fin 15) : proper 6 t.val := (by decide +kernel : ∀ x : Fin 15, proper 6 x.val) t
theorem row7 (t : Fin 15) : proper 7 t.val := (by decide +kernel : ∀ x : Fin 15, proper 7 x.val) t
end A154258.SegmentedPrimeCover.Sharp
