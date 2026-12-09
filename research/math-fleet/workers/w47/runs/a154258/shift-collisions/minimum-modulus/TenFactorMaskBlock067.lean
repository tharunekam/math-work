import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_067 (choice : Nat) (lower : 4288 ≤ choice) (upper : choice < 4352) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 4288 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 4288 64 choice checked lower upper

#print axioms masks_bounded_067

end A154258.TenFactorCertificate
