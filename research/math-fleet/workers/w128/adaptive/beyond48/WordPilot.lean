import WordSearch
import WordReach
namespace FourTermInterval.DensitySweep
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem wordBranch21 : rejectWord Word.canReach 25100172791067 19 = true := by decide +kernel

#print axioms wordBranch21
end FourTermInterval.DensitySweep
