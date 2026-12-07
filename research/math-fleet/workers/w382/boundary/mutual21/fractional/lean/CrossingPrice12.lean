import CrossingWeights
import Mutual21Page12

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price12 : rows12.all primalCovers = true := by decide +kernel

#print axioms price12
end Erdos142Interval90.Mutual21
