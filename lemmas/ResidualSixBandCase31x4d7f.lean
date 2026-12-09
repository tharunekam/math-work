import ResidualSixBand4d7f

/-! Concrete uniform test at N = 31, k = 5. -/
namespace ResidualEffectiveBound

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bandSix31Value4d7f : bandSix4d7f (2^72) 6 (2^(5-1)) 31 3 = true := by
  decide +kernel

#print axioms bandSix31Value4d7f
end ResidualEffectiveBound
