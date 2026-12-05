import W51MixedChecks33

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p78 : ∀ (x : Fin 256) (z : Bool), Good 78 79 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p79 : ∀ (x : Fin 256) (z : Bool), Good 79 80 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p80 : ∀ (x : Fin 256) (z : Bool), Good 80 81 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p81 : ∀ (x : Fin 256) (z : Bool), Good 81 82 x.val z := by decide +kernel

#print axioms p81
end W51.MixedBurstGate
