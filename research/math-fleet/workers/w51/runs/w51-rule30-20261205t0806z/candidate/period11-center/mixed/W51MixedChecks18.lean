import W51MixedChecks17

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p41 : ∀ (x : Fin 256) (z : Bool), Good 41 42 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p42 : ∀ (x : Fin 256) (z : Bool), Good 42 43 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p43 : ∀ (x : Fin 256) (z : Bool), Good 43 44 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p44 : ∀ (x : Fin 256) (z : Bool), Good 44 45 x.val z := by decide +kernel

#print axioms p44
end W51.MixedBurstGate
