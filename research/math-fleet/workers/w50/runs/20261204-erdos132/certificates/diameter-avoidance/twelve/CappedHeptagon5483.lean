import CappedElevenContext
import Heptagon5483

namespace Erdos132.CappedEleven

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

private theorem labels :
    ∀ i j : Fin 7, i < j →
      colour (k:=4) 0x101021148a04a440 i j = Erdos132.Heptagon5483.label i j := by
  decide +kernel

/-- The exceptional capped deletion has the required real cubic chart. -/
theorem normalized_heptagon {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : Context A 7 x R)
    (core : ∀ i j : Fin 7, i < j →
      sqDist (x i.val) (x j.val) = (R (colour (k:=4) 0x101021148a04a440 i j).val)^2) :
    let t := (R 1)^2 / (R 0)^2
    t^3 - 5*t^2 + 6*t - 1 = 0 ∧ (R 2)^2 = (R 0)^2*(t-1)^2 := by
  apply Erdos132.Heptagon5483.normalized (fun i => x i.val) (fun k : Fin 4 => (R k.val)^2)
    (ctx.square_positive 0)
  intro i j hij
  simpa only [labels i j hij] using core i j hij

#print axioms Erdos132.CappedEleven.normalized_heptagon

end Erdos132.CappedEleven
