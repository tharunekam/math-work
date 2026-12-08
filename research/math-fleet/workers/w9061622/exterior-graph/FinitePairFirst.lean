module
public import FinitePairScan
@[expose] public section
namespace Erdos552.FinitePairScan
set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem first_64 : rejectBlock 3 62 = true := by decide +kernel
#print axioms first_64
end Erdos552.FinitePairScan
