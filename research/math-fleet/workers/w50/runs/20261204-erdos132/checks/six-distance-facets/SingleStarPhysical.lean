import SingleStarTerminals
import ReflectedSubwordSoundness

namespace Erdos132.SingleStarPrefix
open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)

/-- An actual eight-site realization of a surviving seven-pin chart forces its
star to be in the affirmative table. Every other surviving word embeds an
already kernel-certified impossible six-site pattern. -/
theorem retained_physical (b : Bank) (ok : checked b=true) (allowedStars : List Nat)
    (rows : List Terminal) (final : terminalsCorrect b allowedStars rows=true)
    (labels : Nat → Nat) (bound : ∀ i,labels i<5)
    (possible : ∀ j<7,pass b (j+1) (path b labels (j+1)) (labels (b.order[j]?.getD 0))=true)
    (p : Fin 8 → Plane) (x : Fin 5 → ℝ) (inj : Function.Injective x) (positive : ∀ c,x c≠0)
    (edges : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=5) (word8 b (path b labels 7)) i j)) :
    path b labels 7∈allowedStars := by
  rcases survives_or_excluded b ok allowedStars rows final labels bound possible with known|bad
  · exact known
  · obtain ⟨w,v,c,embedding⟩ := bad
    letI : NeZero w.k := ⟨Nat.ne_of_gt w.positive⟩
    exact False.elim (Erdos132.PackedSubword.excludes_superword w.upper w.cert w.valid
      (word8 b (path b labels 7)) v c embedding p x inj positive edges)

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.retained_physical
