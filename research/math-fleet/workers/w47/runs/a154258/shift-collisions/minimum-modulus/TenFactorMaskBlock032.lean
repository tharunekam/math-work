import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_032 (choice : Nat) (lower : 2048 ≤ choice) (upper : choice < 2112) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2048 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2048 64 choice checked lower upper

#print axioms masks_bounded_032

end A154258.TenFactorCertificate
