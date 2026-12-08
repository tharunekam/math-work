module

public import SharpTable
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.Sharp
theorem row16 (t : Fin 15) : proper 16 t.val := (by decide +kernel : ∀ x : Fin 15, proper 16 x.val) t
theorem row17 (t : Fin 15) : proper 17 t.val := (by decide +kernel : ∀ x : Fin 15, proper 17 x.val) t
end A154258.SegmentedPrimeCover.Sharp
