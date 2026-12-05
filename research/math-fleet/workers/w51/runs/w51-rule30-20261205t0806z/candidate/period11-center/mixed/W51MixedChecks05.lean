import W51MixedChecks04

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c6 : ∀ (x : Fin 256) (z : Bool), Good 10 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c7 : ∀ (x : Fin 256) (z : Bool), Good 10 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c8 : ∀ (x : Fin 256) (z : Bool), Good 10 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c9 : ∀ (x : Fin 256) (z : Bool), Good 10 10 x.val z := by decide +kernel

#print axioms p10c9
end W51.MixedBurstGate
