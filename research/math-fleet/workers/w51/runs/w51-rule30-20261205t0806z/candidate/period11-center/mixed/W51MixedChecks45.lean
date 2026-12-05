import W51MixedChecks44

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c6 : ∀ (x : Fin 256) (z : Bool), Good 107 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c7 : ∀ (x : Fin 256) (z : Bool), Good 107 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c8 : ∀ (x : Fin 256) (z : Bool), Good 107 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c9 : ∀ (x : Fin 256) (z : Bool), Good 107 107 x.val z := by decide +kernel

#print axioms p107c9
end W51.MixedBurstGate
