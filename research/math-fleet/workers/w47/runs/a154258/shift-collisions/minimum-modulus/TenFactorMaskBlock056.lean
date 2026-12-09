import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_056 (choice : Nat) (lower : 3584 ≤ choice) (upper : choice < 3648) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 3584 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 3584 64 choice checked lower upper

#print axioms masks_bounded_056

end A154258.TenFactorCertificate
