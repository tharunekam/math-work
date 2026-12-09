import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_039 (choice : Nat) (lower : 2496 ≤ choice) (upper : choice < 2560) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2496 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2496 64 choice checked lower upper

#print axioms masks_bounded_039

end A154258.TenFactorCertificate
