module
public import PhysicalPlane521
@[expose] public section
namespace W844.PrefixPlanePilot
open W844.PrefixPlaneSums W844MiddleSlice4_1.CachedLevels
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def accepted521Planes : PLift ((-2997 : Int) * (chunk mask521 32768 : Int) + (value (fun q => chunk (mask521 &&& q) 32768) (planes pos521) : Nat) - (value (fun q => chunk (mask521 &&& q) 32768) (planes neg521) : Nat) = (-17484488 : Int)) := ⟨by decide +kernel⟩
end W844.PrefixPlanePilot
#print axioms W844.PrefixPlanePilot.accepted521Planes
