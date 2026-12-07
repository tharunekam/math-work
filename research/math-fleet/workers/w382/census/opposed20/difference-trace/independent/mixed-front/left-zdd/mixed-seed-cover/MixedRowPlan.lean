import MixedPlan
import RowMixedFront

namespace FourTermInterval.LeftZdd
open Erdos142Interval90.MixedFront (rowExcluded row_excluded_sound)

theorem row_plan_sound {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    (tree : Plan) (fuel id base : Nat)
    (verified : checkWith (rowExcluded cap) tree fuel id base = true) :
    PhysicalClaim fuel id base :=
  plan_sound_with (test := rowExcluded cap)
    (fun _ cut coverage => row_excluded_sound oracle cut coverage) tree fuel id base verified

#print axioms row_plan_sound
end FourTermInterval.LeftZdd
