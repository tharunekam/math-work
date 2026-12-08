module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row18 (t : Fin 15) : proper 18 t.val := (by decide +kernel : ∀ x : Fin 15, proper 18 x.val) t
theorem row19 (t : Fin 15) : proper 19 t.val := (by decide +kernel : ∀ x : Fin 15, proper 19 x.val) t
end A154258.SegmentedPrimeCover.Sharp
