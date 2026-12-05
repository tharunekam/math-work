import W51MixedChecks22

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p52 : ∀ (x : Fin 256) (z : Bool), Good 52 53 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p53 : ∀ (x : Fin 256) (z : Bool), Good 53 54 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p54 : ∀ (x : Fin 256) (z : Bool), Good 54 55 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p55 : ∀ (x : Fin 256) (z : Bool), Good 55 56 x.val z := by decide +kernel

#print axioms p55
end W51.MixedBurstGate
