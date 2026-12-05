import W51MixedChecks25

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c1 : ∀ (x : Fin 256) (z : Bool), Good 63 11 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c2 : ∀ (x : Fin 256) (z : Bool), Good 63 23 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c3 : ∀ (x : Fin 256) (z : Bool), Good 63 37 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c4 : ∀ (x : Fin 256) (z : Bool), Good 63 51 x.val z := by decide +kernel

#print axioms p63c4
end W51.MixedBurstGate
