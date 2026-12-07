import CrossingWeights
import Mutual21Page08

namespace Erdos142Interval90.Mutual21
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem price08 : rows08.all primalCovers = true := by decide +kernel

#print axioms price08
end Erdos142Interval90.Mutual21
