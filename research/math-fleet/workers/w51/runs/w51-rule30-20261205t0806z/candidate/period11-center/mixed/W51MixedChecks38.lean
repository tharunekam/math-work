import W51MixedChecks37

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c2 : ∀ (x : Fin 256) (z : Bool), Good 92 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c3 : ∀ (x : Fin 256) (z : Bool), Good 92 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c4 : ∀ (x : Fin 256) (z : Bool), Good 92 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p92c5 : ∀ (x : Fin 256) (z : Bool), Good 92 64 x.val z := by decide +kernel

#print axioms p92c5
end W51.MixedBurstGate
