import W51MixedChecks11

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p26 : ∀ (x : Fin 256) (z : Bool), Good 26 27 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p27 : ∀ (x : Fin 256) (z : Bool), Good 27 28 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p28 : ∀ (x : Fin 256) (z : Bool), Good 28 29 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p29 : ∀ (x : Fin 256) (z : Bool), Good 29 30 x.val z := by decide +kernel

#print axioms p29
end W51.MixedBurstGate
