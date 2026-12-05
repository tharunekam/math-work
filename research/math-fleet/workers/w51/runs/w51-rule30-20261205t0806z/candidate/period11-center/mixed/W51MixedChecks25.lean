import W51MixedChecks24

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p60 : ∀ (x : Fin 256) (z : Bool), Good 60 61 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p61 : ∀ (x : Fin 256) (z : Bool), Good 61 62 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p62 : ∀ (x : Fin 256) (z : Bool), Good 62 63 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c0 : ∀ (x : Fin 256) (z : Bool), Good 63 0 x.val z := by decide +kernel

#print axioms p63c0
end W51.MixedBurstGate
