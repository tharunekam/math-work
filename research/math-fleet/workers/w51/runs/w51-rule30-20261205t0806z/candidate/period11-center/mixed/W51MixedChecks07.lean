import W51MixedChecks06

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p15 : ∀ (x : Fin 256) (z : Bool), Good 15 16 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p16 : ∀ (x : Fin 256) (z : Bool), Good 16 17 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p17 : ∀ (x : Fin 256) (z : Bool), Good 17 18 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p18 : ∀ (x : Fin 256) (z : Bool), Good 18 19 x.val z := by decide +kernel

#print axioms p18
end W51.MixedBurstGate
