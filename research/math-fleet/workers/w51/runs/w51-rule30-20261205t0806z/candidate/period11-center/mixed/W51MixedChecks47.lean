import W51MixedChecks46

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p112 : ∀ (x : Fin 256) (z : Bool), Good 112 113 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p113 : ∀ (x : Fin 256) (z : Bool), Good 113 114 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p114 : ∀ (x : Fin 256) (z : Bool), Good 114 115 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p115 : ∀ (x : Fin 256) (z : Bool), Good 115 116 x.val z := by decide +kernel

#print axioms p115
end W51.MixedBurstGate
