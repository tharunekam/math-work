import W51MixedChecks02

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p8 : ∀ (x : Fin 256) (z : Bool), Good 8 9 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p9 : ∀ (x : Fin 256) (z : Bool), Good 9 10 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c0 : ∀ (x : Fin 256) (z : Bool), Good 10 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c1 : ∀ (x : Fin 256) (z : Bool), Good 10 11 x.val z := by decide +kernel

#print axioms p10c1
end W51.MixedBurstGate
