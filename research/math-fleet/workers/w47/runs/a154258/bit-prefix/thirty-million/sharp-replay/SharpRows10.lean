module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row10 (t : Fin 15) : proper 10 t.val := (by decide +kernel : ∀ x : Fin 15, proper 10 x.val) t
theorem row11 (t : Fin 15) : proper 11 t.val := (by decide +kernel : ∀ x : Fin 15, proper 11 x.val) t
end A154258.SegmentedPrimeCover.Sharp
