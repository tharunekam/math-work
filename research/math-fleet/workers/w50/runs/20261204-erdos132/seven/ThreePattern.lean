import FiveColors
import GramConnector

namespace Erdos132.Seven

open Erdos132.PlanarGram Erdos132.FiveColors

/-- Long-edge bit vectors in order 01,02,03,12,13,23. The first six
possibilities are single edges and the last four are triangle edge sets. -/
def threePatterns (a b c d e f : Bool) : Prop :=
  let mask : Fin 6 → Bool := ![a,b,c,d,e,f]
  mask = ![true,false,false,false,false,false] ∨
  mask = ![false,true,false,false,false,false] ∨
  mask = ![false,false,true,false,false,false] ∨
  mask = ![false,false,false,true,false,false] ∨
  mask = ![false,false,false,false,true,false] ∨
  mask = ![false,false,false,false,false,true] ∨
  mask = ![true,true,false,true,false,false] ∨
  mask = ![true,false,true,false,true,false] ∨
  mask = ![false,true,true,false,false,true] ∨
  mask = ![false,false,false,true,true,true]

theorem three_gram_iff (a b c d e f : Bool) :
    gramPolynomial (weight a 3) (weight b 3) (weight c 3)
      (weight d 3) (weight e 3) (weight f 3) = 0 ↔ threePatterns a b c d e f := by
  rw [shape_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [shape,factor] <;> unfold threePatterns <;> decide

theorem three_anchor_patterns (p : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (p i) (p j) = s * weight (lab i j) 3) :
    threePatterns (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) := by
  apply (three_gram_iff _ _ _ _ _ _).mp
  exact gram_at_scale p (fun i j => weight (lab i j) 3) hs labels 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos132.Seven

#print axioms Erdos132.Seven.three_gram_iff
#print axioms Erdos132.Seven.three_anchor_patterns
