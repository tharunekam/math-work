import CrossingWeights
import Mutual21Page06

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price06 : rows06.all primalCovers = true := by decide +kernel

#print axioms price06
end Erdos142Interval90.Mutual21
