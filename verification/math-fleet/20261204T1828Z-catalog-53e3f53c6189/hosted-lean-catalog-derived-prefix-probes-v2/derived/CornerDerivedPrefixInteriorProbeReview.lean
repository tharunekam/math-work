import CornerDerivedPrefixReview

/-! One bounded portion of the exact original prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerDerivedPrefixReview

theorem checked_28848 :
    CatalogRupCore.scan rowCheck 28848 256 = true := by
  decide +kernel

theorem physical_28848 {F : Family} (packing : IsPacking 35 F)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : 28848 ≤ i) (upper : i < 29104) :
    (inputRow i).eval b = true := by
  exact scan_physical packing 28848 256 checked_28848 b same i lower upper

#print axioms checked_28848
#print axioms physical_28848
end Packing35.CornerDerivedPrefixReview
