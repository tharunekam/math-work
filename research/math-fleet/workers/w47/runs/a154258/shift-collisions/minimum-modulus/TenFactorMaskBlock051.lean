import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_051 (choice : Nat) (lower : 3264 ≤ choice) (upper : choice < 3328) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 3264 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 3264 64 choice checked lower upper

#print axioms masks_bounded_051

end A154258.TenFactorCertificate
