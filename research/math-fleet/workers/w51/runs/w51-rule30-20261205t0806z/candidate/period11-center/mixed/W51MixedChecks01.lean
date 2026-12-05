import W51MixedGate

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p0 : ∀ (x : Fin 256) (z : Bool), Good 0 1 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p1 : ∀ (x : Fin 256) (z : Bool), Good 1 2 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p2 : ∀ (x : Fin 256) (z : Bool), Good 2 3 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p3 : ∀ (x : Fin 256) (z : Bool), Good 3 4 x.val z := by decide +kernel

#print axioms p3
end W51.MixedBurstGate
