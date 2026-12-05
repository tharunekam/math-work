import W51MixedChecks13

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p34 : ∀ (x : Fin 256) (z : Bool), Good 34 35 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p35 : ∀ (x : Fin 256) (z : Bool), Good 35 36 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c0 : ∀ (x : Fin 256) (z : Bool), Good 36 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c1 : ∀ (x : Fin 256) (z : Bool), Good 36 11 x.val z := by decide +kernel

#print axioms p36c1
end W51.MixedBurstGate
