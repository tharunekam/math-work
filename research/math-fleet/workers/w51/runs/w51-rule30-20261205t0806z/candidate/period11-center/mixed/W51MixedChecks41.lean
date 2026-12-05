import W51MixedChecks40

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p97 : ∀ (x : Fin 256) (z : Bool), Good 97 98 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p98 : ∀ (x : Fin 256) (z : Bool), Good 98 99 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p99 : ∀ (x : Fin 256) (z : Bool), Good 99 100 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p100 : ∀ (x : Fin 256) (z : Bool), Good 100 101 x.val z := by decide +kernel

#print axioms p100
end W51.MixedBurstGate
