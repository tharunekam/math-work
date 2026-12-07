import CrossingWeights
import Mutual21Page01

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price01 : rows01.all primalCovers = true := by decide +kernel

#print axioms price01
end Erdos142Interval90.Mutual21
