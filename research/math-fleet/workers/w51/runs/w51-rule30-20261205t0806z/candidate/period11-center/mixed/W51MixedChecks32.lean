import W51MixedChecks31

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c2 : ∀ (x : Fin 256) (z : Bool), Good 77 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c3 : ∀ (x : Fin 256) (z : Bool), Good 77 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c4 : ∀ (x : Fin 256) (z : Bool), Good 77 51 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c5 : ∀ (x : Fin 256) (z : Bool), Good 77 64 x.val z := by decide +kernel

#print axioms p77c5
end W51.MixedBurstGate
