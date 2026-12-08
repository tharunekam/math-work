module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row24 (t : Fin 15) : proper 24 t.val := (by decide +kernel : ∀ x : Fin 15, proper 24 x.val) t
theorem row25 (t : Fin 15) : proper 25 t.val := (by decide +kernel : ∀ x : Fin 15, proper 25 x.val) t
end A154258.SegmentedPrimeCover.Sharp
