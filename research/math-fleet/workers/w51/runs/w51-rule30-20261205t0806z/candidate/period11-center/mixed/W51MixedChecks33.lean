import W51MixedChecks32

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c6 : ∀ (x : Fin 256) (z : Bool), Good 77 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c7 : ∀ (x : Fin 256) (z : Bool), Good 77 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c8 : ∀ (x : Fin 256) (z : Bool), Good 77 108 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c9 : ∀ (x : Fin 256) (z : Bool), Good 77 77 x.val z := by decide +kernel

#print axioms p77c9
end W51.MixedBurstGate
