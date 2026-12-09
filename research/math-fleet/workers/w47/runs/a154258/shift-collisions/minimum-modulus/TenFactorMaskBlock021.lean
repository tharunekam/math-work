import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_021 (choice : Nat) (lower : 1344 ≤ choice) (upper : choice < 1408) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1344 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1344 64 choice checked lower upper

#print axioms masks_bounded_021

end A154258.TenFactorCertificate
