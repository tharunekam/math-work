import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_018 (choice : Nat) (lower : 1152 ≤ choice) (upper : choice < 1216) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1152 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1152 64 choice checked lower upper

#print axioms masks_bounded_018

end A154258.TenFactorCertificate
