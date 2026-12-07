import QuadProfile

namespace Erdos132.QuadraticPalette
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem low_checked : checked low=true := by decide
theorem high_checked : checked high=true := by decide

#print axioms low_checked
#print axioms high_checked
end Erdos132.QuadraticPalette
