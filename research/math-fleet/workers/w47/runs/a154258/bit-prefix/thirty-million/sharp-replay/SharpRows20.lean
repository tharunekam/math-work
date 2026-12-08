module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row20 (t : Fin 15) : proper 20 t.val := (by decide +kernel : ∀ x : Fin 15, proper 20 x.val) t
theorem row21 (t : Fin 15) : proper 21 t.val := (by decide +kernel : ∀ x : Fin 15, proper 21 x.val) t
end A154258.SegmentedPrimeCover.Sharp
