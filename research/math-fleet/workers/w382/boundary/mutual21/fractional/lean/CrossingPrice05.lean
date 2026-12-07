import CrossingWeights
import Mutual21Page05

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price05 : rows05.all primalCovers = true := by decide +kernel

#print axioms price05
end Erdos142Interval90.Mutual21
