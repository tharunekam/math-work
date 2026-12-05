import W51MixedChecks48

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p120 : ∀ (x : Fin 256) (z : Bool), Good 120 121 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p121 : ∀ (x : Fin 256) (z : Bool), Good 121 122 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c0 : ∀ (x : Fin 256) (z : Bool), Good 122 0 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p122c1 : ∀ (x : Fin 256) (z : Bool), Good 122 11 x.val z := by decide +kernel

#print axioms p122c1
end W51.MixedBurstGate
