import ResidualSixBand4d7f

/-! Concrete uniform test at N = 41, k = 6. -/
namespace ResidualEffectiveBound

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bandSix41Value4d7f : bandSix4d7f (2^72) 6 (2^(6-1)) 41 3 = true := by
  decide +kernel

#print axioms bandSix41Value4d7f
end ResidualEffectiveBound
