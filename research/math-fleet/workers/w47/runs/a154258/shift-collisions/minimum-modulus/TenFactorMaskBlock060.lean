import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_060 (choice : Nat) (lower : 3840 ≤ choice) (upper : choice < 3904) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 3840 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 3840 64 choice checked lower upper

#print axioms masks_bounded_060

end A154258.TenFactorCertificate
