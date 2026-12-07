import CrossingWeights
import Mutual21Page24

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price24 : rows24.all primalCovers = true := by decide +kernel

#print axioms price24
end Erdos142Interval90.Mutual21
