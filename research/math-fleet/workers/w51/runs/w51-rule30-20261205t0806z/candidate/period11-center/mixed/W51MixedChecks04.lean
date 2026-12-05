import W51MixedChecks03

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c2 : ∀ (x : Fin 256) (z : Bool), Good 10 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c3 : ∀ (x : Fin 256) (z : Bool), Good 10 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c4 : ∀ (x : Fin 256) (z : Bool), Good 10 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p10c5 : ∀ (x : Fin 256) (z : Bool), Good 10 64 x.val z := by decide +kernel

#print axioms p10c5
end W51.MixedBurstGate
