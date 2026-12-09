import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_046 (choice : Nat) (lower : 2944 ≤ choice) (upper : choice < 3008) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2944 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2944 64 choice checked lower upper

#print axioms masks_bounded_046

end A154258.TenFactorCertificate
