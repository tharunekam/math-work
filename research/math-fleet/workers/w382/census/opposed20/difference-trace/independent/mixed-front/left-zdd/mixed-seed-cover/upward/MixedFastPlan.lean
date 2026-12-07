import NearUpComplete
import MixedPlan

namespace FourTermInterval.LeftZdd
open FourTermInterval.NearUp

theorem fast_plan_sound {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    (tree : Plan) (fuel id base : Nat)
    (verified : checkWith (fast up cap) tree fuel id base = true) : PhysicalClaim fuel id base :=
  plan_sound_with (test := fast up cap) (fun _ cut coverage =>
    fast_sound all_cells all_positive oracle cut coverage) tree fuel id base verified

#print axioms fast_plan_sound
end FourTermInterval.LeftZdd
