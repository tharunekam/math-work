import W51MixedChecks23

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p56 : ∀ (x : Fin 256) (z : Bool), Good 56 57 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p57 : ∀ (x : Fin 256) (z : Bool), Good 57 58 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p58 : ∀ (x : Fin 256) (z : Bool), Good 58 59 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p59 : ∀ (x : Fin 256) (z : Bool), Good 59 60 x.val z := by decide +kernel

#print axioms p59
end W51.MixedBurstGate
