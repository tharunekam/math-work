import CrossingWeights
import Mutual21Page21

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price21 : rows21.all primalCovers = true := by decide +kernel

#print axioms price21
end Erdos142Interval90.Mutual21
