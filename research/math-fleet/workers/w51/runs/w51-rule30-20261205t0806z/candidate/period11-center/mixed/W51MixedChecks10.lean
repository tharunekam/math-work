import W51MixedChecks09

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c5 : ∀ (x : Fin 256) (z : Bool), Good 22 64 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c6 : ∀ (x : Fin 256) (z : Bool), Good 22 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c7 : ∀ (x : Fin 256) (z : Bool), Good 22 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c8 : ∀ (x : Fin 256) (z : Bool), Good 22 108 x.val z := by decide +kernel

#print axioms p22c8
end W51.MixedBurstGate
