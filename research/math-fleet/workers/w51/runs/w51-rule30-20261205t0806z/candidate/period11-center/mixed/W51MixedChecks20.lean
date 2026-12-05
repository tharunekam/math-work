import W51MixedChecks19

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p49 : ∀ (x : Fin 256) (z : Bool), Good 49 50 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c0 : ∀ (x : Fin 256) (z : Bool), Good 50 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c1 : ∀ (x : Fin 256) (z : Bool), Good 50 11 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p50c2 : ∀ (x : Fin 256) (z : Bool), Good 50 23 x.val z := by decide +kernel

#print axioms p50c2
end W51.MixedBurstGate
