import Orientation139
import HalfDisjunction

/-! Use the same weighted 102-cell assertion in both 139-cell halves of the original coloring. -/

namespace Green17Orientation139
open Green17Prefix204 Green17Tight139

theorem twenty_two_if_positive (proof : PositivePrefix) (f : Nat → Bool) (h : Original278 f) :
    22≤count f 0 278 := by
  have each (s : Nat) (small : s+139≤278) : 11≤count f s 139 := by
    have out := eleven_if_positive proof (fun j => f (s+j)) (restrict f h s small)
    simpa only [translated_count,Nat.add_zero] using out
  have l := each 0 (by decide)
  have r := each 139 (by decide)
  have join : count f 0 278=count f 0 139+count f 139 139 := count_join f 0 139 139
  omega

#print axioms twenty_two_if_positive
end Green17Orientation139
