import W51MixedChecks43

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c2 : ∀ (x : Fin 256) (z : Bool), Good 107 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c3 : ∀ (x : Fin 256) (z : Bool), Good 107 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c4 : ∀ (x : Fin 256) (z : Bool), Good 107 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c5 : ∀ (x : Fin 256) (z : Bool), Good 107 64 x.val z := by decide +kernel

#print axioms p107c5
end W51.MixedBurstGate
