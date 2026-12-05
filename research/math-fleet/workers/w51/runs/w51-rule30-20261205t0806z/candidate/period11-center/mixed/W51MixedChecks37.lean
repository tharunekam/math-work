import W51MixedChecks36

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p90 : ∀ (x : Fin 256) (z : Bool), Good 90 91 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p91 : ∀ (x : Fin 256) (z : Bool), Good 91 92 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c0 : ∀ (x : Fin 256) (z : Bool), Good 92 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c1 : ∀ (x : Fin 256) (z : Bool), Good 92 11 x.val z := by decide +kernel

#print axioms p92c1
end W51.MixedBurstGate
