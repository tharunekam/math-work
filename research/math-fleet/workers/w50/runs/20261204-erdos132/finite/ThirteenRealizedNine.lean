import ThirteenCensusRealized
import NineCoreCanonicalCount

namespace Erdos132.ThirteenCensusExistence
open Erdos132.ThirteenCuts (Cut allInputs)
open Erdos132.ThirteenOrbitRealization (HasModel)

theorem realized_nine {q : Cut} (listed : ∃ group ∈ allInputs, q ∈ group) : HasModel q.word :=
  covered_realized (Erdos132.ThirteenNineOrbit.covered (Erdos132.ThirteenNineOrbit.all_cuts listed))

end Erdos132.ThirteenCensusExistence
#print axioms Erdos132.ThirteenCensusExistence.realized_nine
