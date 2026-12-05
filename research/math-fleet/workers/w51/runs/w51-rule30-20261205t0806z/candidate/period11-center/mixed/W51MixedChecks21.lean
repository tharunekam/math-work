import W51MixedChecks20

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c3 : ∀ (x : Fin 256) (z : Bool), Good 50 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c4 : ∀ (x : Fin 256) (z : Bool), Good 50 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c5 : ∀ (x : Fin 256) (z : Bool), Good 50 64 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c6 : ∀ (x : Fin 256) (z : Bool), Good 50 78 x.val z := by decide +kernel

#print axioms p50c6
end W51.MixedBurstGate
