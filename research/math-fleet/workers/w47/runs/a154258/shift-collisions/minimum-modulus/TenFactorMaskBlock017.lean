import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_017 (choice : Nat) (lower : 1088 ≤ choice) (upper : choice < 1152) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1088 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1088 64 choice checked lower upper

#print axioms masks_bounded_017

end A154258.TenFactorCertificate
