import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem mask_row_zero_bounded : masks 0 ⊆ Finset.range 255 := by
  have checked : maskBlockChecked 0 1 = true := by decide +kernel
  exact mask_subset_of_checked_block 0 1 0 checked (by omega) (by omega)

#print axioms mask_row_zero_bounded

end A154258.TenFactorCertificate
