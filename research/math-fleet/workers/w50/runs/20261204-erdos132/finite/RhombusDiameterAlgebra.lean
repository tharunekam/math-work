module
prelude
public import Init.Grind
public section
namespace Erdos132.RhombusDiameterAlgebra
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Four evaluations of the same pin difference eliminate the four side lengths. -/
theorem diagonal (K ab cd ac ad bc bd : R)
    (A : K=ab-ac-ad) (B : K=ab-bc-bd)
    (C : K=ac+bc-cd) (D : K=ad+bd-cd) :
    4*K=2*(ab-cd) := by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem excludes (ax bx cx dx ab cd : R)
    (h : 4*(ax+bx-cx-dx)=2*(ab-cd))
    (first : ax ≤ cx) (second : bx ≤ dx) (strict : cd < ab) : False := by
  grind

end Erdos132.RhombusDiameterAlgebra
#print axioms Erdos132.RhombusDiameterAlgebra.diagonal
#print axioms Erdos132.RhombusDiameterAlgebra.excludes
