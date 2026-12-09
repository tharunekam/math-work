import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_079 (choice : Nat) (lower : 5056 ≤ choice) (upper : choice < 5120) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 5056 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 5056 64 choice checked lower upper

#print axioms masks_bounded_079

end A154258.TenFactorCertificate
