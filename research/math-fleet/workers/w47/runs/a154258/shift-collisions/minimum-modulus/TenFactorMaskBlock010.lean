import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_010 (choice : Nat) (lower : 640 ≤ choice) (upper : choice < 704) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 640 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 640 64 choice checked lower upper

#print axioms masks_bounded_010

end A154258.TenFactorCertificate
