import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_023 (choice : Nat) (lower : 1472 ≤ choice) (upper : choice < 1536) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1472 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1472 64 choice checked lower upper

#print axioms masks_bounded_023

end A154258.TenFactorCertificate
