import W51MixedChecks30

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p75 : ∀ (x : Fin 256) (z : Bool), Good 75 76 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p76 : ∀ (x : Fin 256) (z : Bool), Good 76 77 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c0 : ∀ (x : Fin 256) (z : Bool), Good 77 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p77c1 : ∀ (x : Fin 256) (z : Bool), Good 77 11 x.val z := by decide +kernel

#print axioms p77c1
end W51.MixedBurstGate
