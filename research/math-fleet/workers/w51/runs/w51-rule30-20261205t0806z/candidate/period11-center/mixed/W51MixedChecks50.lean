import W51MixedChecks49

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c2 : ∀ (x : Fin 256) (z : Bool), Good 122 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c3 : ∀ (x : Fin 256) (z : Bool), Good 122 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c4 : ∀ (x : Fin 256) (z : Bool), Good 122 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c5 : ∀ (x : Fin 256) (z : Bool), Good 122 64 x.val z := by decide +kernel

#print axioms p122c5
end W51.MixedBurstGate
