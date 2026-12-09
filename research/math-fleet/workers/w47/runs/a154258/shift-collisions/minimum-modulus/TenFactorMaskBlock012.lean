import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_012 (choice : Nat) (lower : 768 ≤ choice) (upper : choice < 832) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 768 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 768 64 choice checked lower upper

#print axioms masks_bounded_012

end A154258.TenFactorCertificate
