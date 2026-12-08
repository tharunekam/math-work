module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row4 (t : Fin 15) : proper 4 t.val := (by decide +kernel : ∀ x : Fin 15, proper 4 x.val) t
theorem row5 (t : Fin 15) : proper 5 t.val := (by decide +kernel : ∀ x : Fin 15, proper 5 x.val) t
end A154258.SegmentedPrimeCover.Sharp
