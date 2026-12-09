import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_080 (choice : Nat) (lower : 5120 ≤ choice) (upper : choice < 5148) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 5120 28 = true := by decide +kernel
  exact mask_subset_of_checked_block 5120 28 choice checked lower upper

#print axioms masks_bounded_080

end A154258.TenFactorCertificate
