import Mathlib.Algebra.Group.Int.Even

namespace Erdos132.IntegralProjection

theorem catalogue_discriminants :
    ([-60,-15,8,12,24,48,96,108,112,132,180,192,297,432,768,1008] : List ℤ).all (fun z => decide (¬ IsSquare z)) = true := by
  decide +kernel

end Erdos132.IntegralProjection
#print axioms Erdos132.IntegralProjection.catalogue_discriminants
