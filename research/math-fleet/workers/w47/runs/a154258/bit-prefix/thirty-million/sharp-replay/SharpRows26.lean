module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row26 (t : Fin 15) : proper 26 t.val := (by decide +kernel : ∀ x : Fin 15, proper 26 x.val) t
theorem row27 (t : Fin 15) : proper 27 t.val := (by decide +kernel : ∀ x : Fin 15, proper 27 x.val) t
end A154258.SegmentedPrimeCover.Sharp
