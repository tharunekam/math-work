import W51MixedChecks07

namespace W51.MixedBurstGate
open W51.Word13
set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p19 : ∀ (x : Fin 256) (z : Bool), Good 19 20 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p20 : ∀ (x : Fin 256) (z : Bool), Good 20 21 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p21 : ∀ (x : Fin 256) (z : Bool), Good 21 22 x.val z := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem p22c0 : ∀ (x : Fin 256) (z : Bool), Good 22 0 x.val z := by decide +kernel

#print axioms p22c0
end W51.MixedBurstGate
