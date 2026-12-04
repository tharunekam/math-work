import CornerDerivedPrefixReview

/-! One bounded portion of the exact original prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerDerivedPrefixReview

theorem checked_53424 :
    CatalogRupCore.scan rowCheck 53424 256 = true := by
  decide +kernel

theorem physical_53424 {F : Family} (packing : IsPacking 35 F)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : 53424 ≤ i) (upper : i < 53680) :
    (inputRow i).eval b = true := by
  exact scan_physical packing 53424 256 checked_53424 b same i lower upper

#print axioms checked_53424
#print axioms physical_53424
end Packing35.CornerDerivedPrefixReview
