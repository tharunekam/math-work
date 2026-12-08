import SixPinSigned
import ReflectedSubwordSoundness

namespace Erdos132.SixPinSigned

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

theorem Lift.excludes (r : Lift) [NeZero r.order] [NeZero r.source.order]
    (hsource : r.source.valid = true) (hmap : r.valid = true)
    (p : Fin r.order → Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ a, x a ≠ 0)
    (seen : ∀ i j, i<j → sqDist (p i) (p j) = x (colour (k:=5) r.word i j)) : False :=
  Erdos132.PackedSubword.excludes_superword (by decide) r.source.cert hsource
    r.word r.sites r.hues hmap p x inj positive seen

end Erdos132.SixPinSigned
#print axioms Erdos132.SixPinSigned.Lift.excludes
