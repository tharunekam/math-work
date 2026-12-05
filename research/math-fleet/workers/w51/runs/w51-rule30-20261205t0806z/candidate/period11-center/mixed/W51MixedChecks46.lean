import W51MixedChecks45

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p108 : ∀ (x : Fin 256) (z : Bool), Good 108 109 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p109 : ∀ (x : Fin 256) (z : Bool), Good 109 110 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p110 : ∀ (x : Fin 256) (z : Bool), Good 110 111 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p111 : ∀ (x : Fin 256) (z : Bool), Good 111 112 x.val z := by decide +kernel

#print axioms p111
end W51.MixedBurstGate
