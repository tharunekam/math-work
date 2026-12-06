import ThirteenCensusExistence
import TriangularWordPhysicalModel

namespace Erdos132.ThirteenCensusExistence

open Erdos132.ThirteenOrbitRealization (HasModel)
open Erdos132.ThirteenWordOrbit (Covered)
open Erdos132.WordFrequency (census)

/-- Every listed word is the exact edge equality pattern of thirteen
distinct physical points, using the concrete lattice or regular model. -/
theorem realized {w : ℕ} (listed : ∃ group ∈ census, ∃ piece ∈ group, w ∈ piece) : HasModel w :=
  all_10099 TriangularWordPhysicalModel.physical listed

theorem covered_realized {w : ℕ} (covered : Covered w) : HasModel w :=
  of_valid_models TriangularWordPhysicalModel.physical covered

end Erdos132.ThirteenCensusExistence
#print axioms Erdos132.ThirteenCensusExistence.realized
#print axioms Erdos132.ThirteenCensusExistence.covered_realized
