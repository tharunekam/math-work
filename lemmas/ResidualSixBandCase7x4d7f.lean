import ResidualSixBand4d7f

/-! Concrete uniform test at N = 7, k = 3. -/
namespace ResidualEffectiveBound

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bandSix7Value4d7f : bandSix4d7f (2^72) 6 (2^(3-1)) 7 3 = true := by
  decide +kernel

#print axioms bandSix7Value4d7f
end ResidualEffectiveBound
