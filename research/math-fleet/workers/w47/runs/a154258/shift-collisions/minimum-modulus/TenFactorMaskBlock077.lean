import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_077 (choice : Nat) (lower : 4928 ≤ choice) (upper : choice < 4992) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 4928 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 4928 64 choice checked lower upper

#print axioms masks_bounded_077

end A154258.TenFactorCertificate
