import PhysicalCatalogueInduction
import PhysicalTenGraphCore

namespace Erdos132.PhysicalTenGraph
open Erdos132.PhysicalCensusLaws
theorem classify (E : V→V→Bool) (C : Laws E) : Star E ∨ Four E :=
  classify_of_rows PhysicalMinorCertificate.certified E C
end Erdos132.PhysicalTenGraph
#print axioms Erdos132.PhysicalTenGraph.classify
