import W51MixedChecks38

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c6 : ∀ (x : Fin 256) (z : Bool), Good 92 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c7 : ∀ (x : Fin 256) (z : Bool), Good 92 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c8 : ∀ (x : Fin 256) (z : Bool), Good 92 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c9 : ∀ (x : Fin 256) (z : Bool), Good 92 92 x.val z := by decide +kernel

#print axioms p92c9
end W51.MixedBurstGate
