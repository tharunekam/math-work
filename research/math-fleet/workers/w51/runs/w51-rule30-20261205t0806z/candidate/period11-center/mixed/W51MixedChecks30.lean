import W51MixedChecks29

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p71 : ∀ (x : Fin 256) (z : Bool), Good 71 72 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p72 : ∀ (x : Fin 256) (z : Bool), Good 72 73 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p73 : ∀ (x : Fin 256) (z : Bool), Good 73 74 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p74 : ∀ (x : Fin 256) (z : Bool), Good 74 75 x.val z := by decide +kernel

#print axioms p74
end W51.MixedBurstGate
