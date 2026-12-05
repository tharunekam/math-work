import W51MixedChecks35

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p86 : ∀ (x : Fin 256) (z : Bool), Good 86 87 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p87 : ∀ (x : Fin 256) (z : Bool), Good 87 88 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p88 : ∀ (x : Fin 256) (z : Bool), Good 88 89 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p89 : ∀ (x : Fin 256) (z : Bool), Good 89 90 x.val z := by decide +kernel

#print axioms p89
end W51.MixedBurstGate
