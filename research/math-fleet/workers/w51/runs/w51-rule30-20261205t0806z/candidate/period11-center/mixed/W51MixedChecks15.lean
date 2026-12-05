import W51MixedChecks14

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c2 : ∀ (x : Fin 256) (z : Bool), Good 36 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c3 : ∀ (x : Fin 256) (z : Bool), Good 36 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c4 : ∀ (x : Fin 256) (z : Bool), Good 36 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p36c5 : ∀ (x : Fin 256) (z : Bool), Good 36 64 x.val z := by decide +kernel

#print axioms p36c5
end W51.MixedBurstGate
