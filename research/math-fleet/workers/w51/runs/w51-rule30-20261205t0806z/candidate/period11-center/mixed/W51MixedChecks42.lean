import W51MixedChecks41

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p101 : ∀ (x : Fin 256) (z : Bool), Good 101 102 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p102 : ∀ (x : Fin 256) (z : Bool), Good 102 103 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p103 : ∀ (x : Fin 256) (z : Bool), Good 103 104 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p104 : ∀ (x : Fin 256) (z : Bool), Good 104 105 x.val z := by decide +kernel

#print axioms p104
end W51.MixedBurstGate
