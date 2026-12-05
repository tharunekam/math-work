import W51MixedChecks05

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p11 : ∀ (x : Fin 256) (z : Bool), Good 11 12 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p12 : ∀ (x : Fin 256) (z : Bool), Good 12 13 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p13 : ∀ (x : Fin 256) (z : Bool), Good 13 14 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p14 : ∀ (x : Fin 256) (z : Bool), Good 14 15 x.val z := by decide +kernel

#print axioms p14
end W51.MixedBurstGate
