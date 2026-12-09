import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_029 (choice : Nat) (lower : 1856 ≤ choice) (upper : choice < 1920) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 1856 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 1856 64 choice checked lower upper

#print axioms masks_bounded_029

end A154258.TenFactorCertificate
