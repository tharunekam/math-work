import W51MixedChecks08

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c1 : ∀ (x : Fin 256) (z : Bool), Good 22 11 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c2 : ∀ (x : Fin 256) (z : Bool), Good 22 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c3 : ∀ (x : Fin 256) (z : Bool), Good 22 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c4 : ∀ (x : Fin 256) (z : Bool), Good 22 51 x.val z := by decide +kernel

#print axioms p22c4
end W51.MixedBurstGate
