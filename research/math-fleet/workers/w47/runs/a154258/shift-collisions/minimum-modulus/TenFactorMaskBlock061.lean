import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_061 (choice : Nat) (lower : 3904 ≤ choice) (upper : choice < 3968) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 3904 64 = true := by decide +kernel
  exact mask_subset_of_checked_block 3904 64 choice checked lower upper

#print axioms masks_bounded_061

end A154258.TenFactorCertificate
