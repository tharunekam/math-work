import CrossingWeights
import Mutual21Page03

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price03 : rows03.all primalCovers = true := by decide +kernel

#print axioms price03
end Erdos142Interval90.Mutual21
