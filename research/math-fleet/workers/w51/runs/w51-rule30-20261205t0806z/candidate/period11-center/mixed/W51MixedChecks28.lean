import W51MixedChecks27

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p63c9 : ∀ (x : Fin 256) (z : Bool), Good 63 63 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p64 : ∀ (x : Fin 256) (z : Bool), Good 64 65 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p65 : ∀ (x : Fin 256) (z : Bool), Good 65 66 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p66 : ∀ (x : Fin 256) (z : Bool), Good 66 67 x.val z := by decide +kernel

#print axioms p66
end W51.MixedBurstGate
