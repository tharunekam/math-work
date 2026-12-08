import ShortStarCover
import ReflectedSubwordSoundness

namespace Erdos132.ShortStarCover

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

/-- A single selected pair of distance stars cannot occur physically,
irrespective of its joining distance in the five-color palette. -/
theorem incompatible {b : Erdos132.SevenAnchorPairs.Bank} {g : Ban} (good : g.sound b=true)
    (c : Fin 5) (p : Fin 9 → Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x)
    (positive : ∀ a,x a≠0)
    (seen : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=5) (pairWord b g.u g.v c) i j)) : False := by
  obtain ⟨w,ok⟩ := witness_for_color good c.isLt
  obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positiveN,positiveK,width⟩ := of_decide_eq_true bound
  letI : NeZero w.n := ⟨Nat.ne_of_gt positiveN⟩
  letI : NeZero w.k := ⟨Nat.ne_of_gt positiveK⟩
  obtain ⟨cert,embedding⟩ := Bool.and_eq_true_iff.mp rest
  exact Erdos132.PackedSubword.excludes_superword width w.cert cert
    (pairWord b g.u g.v c) w.sites w.colors embedding p x inj positive seen

end Erdos132.ShortStarCover
#print axioms Erdos132.ShortStarCover.incompatible
