import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_045 (choice : Nat) (lower : 2880 ≤ choice) (upper : choice < 2944) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2880 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2880 64 choice checked lower upper

#print axioms masks_bounded_045

end A154258.TenFactorCertificate
