import W51MixedChecks28

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p67 : ∀ (x : Fin 256) (z : Bool), Good 67 68 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p68 : ∀ (x : Fin 256) (z : Bool), Good 68 69 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p69 : ∀ (x : Fin 256) (z : Bool), Good 69 70 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p70 : ∀ (x : Fin 256) (z : Bool), Good 70 71 x.val z := by decide +kernel

#print axioms p70
end W51.MixedBurstGate
