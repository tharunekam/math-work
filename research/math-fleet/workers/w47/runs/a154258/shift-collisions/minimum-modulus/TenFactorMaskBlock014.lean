import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_014 (choice : Nat) (lower : 896 ≤ choice) (upper : choice < 960) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 896 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 896 64 choice checked lower upper

#print axioms masks_bounded_014

end A154258.TenFactorCertificate
