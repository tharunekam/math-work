import W51MixedChecks10

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c9 : ∀ (x : Fin 256) (z : Bool), Good 22 22 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p23 : ∀ (x : Fin 256) (z : Bool), Good 23 24 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p24 : ∀ (x : Fin 256) (z : Bool), Good 24 25 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p25 : ∀ (x : Fin 256) (z : Bool), Good 25 26 x.val z := by decide +kernel

#print axioms p25
end W51.MixedBurstGate
