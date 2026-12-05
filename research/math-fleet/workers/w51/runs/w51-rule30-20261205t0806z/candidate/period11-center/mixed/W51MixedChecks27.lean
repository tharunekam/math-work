import W51MixedChecks26

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c5 : ∀ (x : Fin 256) (z : Bool), Good 63 64 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c6 : ∀ (x : Fin 256) (z : Bool), Good 63 78 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c7 : ∀ (x : Fin 256) (z : Bool), Good 63 93 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c8 : ∀ (x : Fin 256) (z : Bool), Good 63 108 x.val z := by decide +kernel

#print axioms p63c8
end W51.MixedBurstGate
