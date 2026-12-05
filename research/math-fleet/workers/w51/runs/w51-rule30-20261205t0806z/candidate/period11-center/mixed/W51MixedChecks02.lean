import W51MixedChecks01

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p4 : ∀ (x : Fin 256) (z : Bool), Good 4 5 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p5 : ∀ (x : Fin 256) (z : Bool), Good 5 6 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p6 : ∀ (x : Fin 256) (z : Bool), Good 6 7 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p7 : ∀ (x : Fin 256) (z : Bool), Good 7 8 x.val z := by decide +kernel

#print axioms p7
end W51.MixedBurstGate
