import CornerDerivedPrefixReview

/-! One bounded portion of the exact original prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerDerivedPrefixReview

theorem checked_00060 :
    CatalogRupCore.scan rowCheck 60 111 = true := by
  decide +kernel

theorem physical_00060 {F : Family} (packing : IsPacking 35 F)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : 60 ≤ i) (upper : i < 171) :
    (inputRow i).eval b = true := by
  exact scan_physical packing 60 111 checked_00060 b same i lower upper

#print axioms checked_00060
#print axioms physical_00060
end Packing35.CornerDerivedPrefixReview
