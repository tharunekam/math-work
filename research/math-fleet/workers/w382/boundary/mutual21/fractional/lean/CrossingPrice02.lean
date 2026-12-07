import CrossingWeights
import Mutual21Page02

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price02 : rows02.all primalCovers = true := by decide +kernel

#print axioms price02
end Erdos142Interval90.Mutual21
