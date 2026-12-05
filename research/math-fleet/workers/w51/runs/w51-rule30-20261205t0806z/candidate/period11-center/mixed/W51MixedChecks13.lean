import W51MixedChecks12

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p30 : ∀ (x : Fin 256) (z : Bool), Good 30 31 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p31 : ∀ (x : Fin 256) (z : Bool), Good 31 32 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p32 : ∀ (x : Fin 256) (z : Bool), Good 32 33 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p33 : ∀ (x : Fin 256) (z : Bool), Good 33 34 x.val z := by decide +kernel

#print axioms p33
end W51.MixedBurstGate
