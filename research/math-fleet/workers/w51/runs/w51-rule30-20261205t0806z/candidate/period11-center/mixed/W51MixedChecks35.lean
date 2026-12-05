import W51MixedChecks34

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p82 : ∀ (x : Fin 256) (z : Bool), Good 82 83 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p83 : ∀ (x : Fin 256) (z : Bool), Good 83 84 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p84 : ∀ (x : Fin 256) (z : Bool), Good 84 85 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p85 : ∀ (x : Fin 256) (z : Bool), Good 85 86 x.val z := by decide +kernel

#print axioms p85
end W51.MixedBurstGate
