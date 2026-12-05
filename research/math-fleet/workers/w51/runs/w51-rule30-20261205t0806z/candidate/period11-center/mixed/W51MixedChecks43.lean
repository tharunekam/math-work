import W51MixedChecks42

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p105 : ∀ (x : Fin 256) (z : Bool), Good 105 106 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p106 : ∀ (x : Fin 256) (z : Bool), Good 106 107 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c0 : ∀ (x : Fin 256) (z : Bool), Good 107 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p107c1 : ∀ (x : Fin 256) (z : Bool), Good 107 11 x.val z := by decide +kernel

#print axioms p107c1
end W51.MixedBurstGate
