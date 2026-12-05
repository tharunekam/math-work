import W51MixedChecks39

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p93 : ∀ (x : Fin 256) (z : Bool), Good 93 94 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p94 : ∀ (x : Fin 256) (z : Bool), Good 94 95 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p95 : ∀ (x : Fin 256) (z : Bool), Good 95 96 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p96 : ∀ (x : Fin 256) (z : Bool), Good 96 97 x.val z := by decide +kernel

#print axioms p96
end W51.MixedBurstGate
