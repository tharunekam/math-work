import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_036 (choice : Nat) (lower : 2304 ≤ choice) (upper : choice < 2368) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 2304 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 2304 64 choice checked lower upper

#print axioms masks_bounded_036

end A154258.TenFactorCertificate
