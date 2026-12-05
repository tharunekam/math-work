import W51MixedChecks50

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c6 : ∀ (x : Fin 256) (z : Bool), Good 122 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c7 : ∀ (x : Fin 256) (z : Bool), Good 122 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c8 : ∀ (x : Fin 256) (z : Bool), Good 122 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c9 : ∀ (x : Fin 256) (z : Bool), Good 122 122 x.val z := by decide +kernel

#print axioms p122c9
end W51.MixedBurstGate
