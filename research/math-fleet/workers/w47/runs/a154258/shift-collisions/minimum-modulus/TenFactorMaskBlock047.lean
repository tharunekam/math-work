import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_047 (choice : Nat) (lower : 3008 ≤ choice) (upper : choice < 3072) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 3008 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 3008 64 choice checked lower upper

#print axioms masks_bounded_047

end A154258.TenFactorCertificate
