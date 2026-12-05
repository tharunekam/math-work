import W51MixedChecks21

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c7 : ∀ (x : Fin 256) (z : Bool), Good 50 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c8 : ∀ (x : Fin 256) (z : Bool), Good 50 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c9 : ∀ (x : Fin 256) (z : Bool), Good 50 50 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p51 : ∀ (x : Fin 256) (z : Bool), Good 51 52 x.val z := by decide +kernel

#print axioms p51
end W51.MixedBurstGate
