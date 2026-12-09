import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_033 (choice : Nat) (lower : 2112 ≤ choice) (upper : choice < 2176) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2112 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2112 64 choice checked lower upper

#print axioms masks_bounded_033

end A154258.TenFactorCertificate
