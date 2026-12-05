import W51MixedChecks16

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p37 : ∀ (x : Fin 256) (z : Bool), Good 37 38 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p38 : ∀ (x : Fin 256) (z : Bool), Good 38 39 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p39 : ∀ (x : Fin 256) (z : Bool), Good 39 40 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p40 : ∀ (x : Fin 256) (z : Bool), Good 40 41 x.val z := by decide +kernel

#print axioms p40
end W51.MixedBurstGate
