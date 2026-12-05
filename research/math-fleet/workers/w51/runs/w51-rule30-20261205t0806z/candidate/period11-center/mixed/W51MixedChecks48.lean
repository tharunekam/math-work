import W51MixedChecks47

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p116 : ∀ (x : Fin 256) (z : Bool), Good 116 117 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p117 : ∀ (x : Fin 256) (z : Bool), Good 117 118 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p118 : ∀ (x : Fin 256) (z : Bool), Good 118 119 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p119 : ∀ (x : Fin 256) (z : Bool), Good 119 120 x.val z := by decide +kernel

#print axioms p119
end W51.MixedBurstGate
