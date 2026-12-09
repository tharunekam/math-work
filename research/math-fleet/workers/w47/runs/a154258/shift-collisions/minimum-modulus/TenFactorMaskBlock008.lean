import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_008 (choice : Nat) (lower : 512 ≤ choice) (upper : choice < 576) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 512 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 512 64 choice checked lower upper

#print axioms masks_bounded_008

end A154258.TenFactorCertificate
