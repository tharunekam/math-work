import W51MixedChecks15

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c6 : ∀ (x : Fin 256) (z : Bool), Good 36 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c7 : ∀ (x : Fin 256) (z : Bool), Good 36 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c8 : ∀ (x : Fin 256) (z : Bool), Good 36 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c9 : ∀ (x : Fin 256) (z : Bool), Good 36 36 x.val z := by decide +kernel

#print axioms p36c9
end W51.MixedBurstGate
