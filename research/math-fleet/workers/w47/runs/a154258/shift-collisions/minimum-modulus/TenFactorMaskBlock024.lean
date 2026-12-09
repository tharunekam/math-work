import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_024 (choice : Nat) (lower : 1536 ≤ choice) (upper : choice < 1600) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1536 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1536 64 choice checked lower upper

#print axioms masks_bounded_024

end A154258.TenFactorCertificate
