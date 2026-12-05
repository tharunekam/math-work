import W51MixedChecks18

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p45 : ∀ (x : Fin 256) (z : Bool), Good 45 46 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p46 : ∀ (x : Fin 256) (z : Bool), Good 46 47 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p47 : ∀ (x : Fin 256) (z : Bool), Good 47 48 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p48 : ∀ (x : Fin 256) (z : Bool), Good 48 49 x.val z := by decide +kernel

#print axioms p48
end W51.MixedBurstGate
