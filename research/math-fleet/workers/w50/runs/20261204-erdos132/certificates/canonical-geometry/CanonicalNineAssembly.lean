import CanonicalInduction
import CanonicalComplete

namespace Erdos132.Coverage.CanonicalNineAssembly
open CanonicalGeometry

/-- A nine-site realization has one of the four catalogued models whenever the early
six-site cover and its exact geometric exclusions have been established. -/
theorem nine (roots : ProfileGeometry.RootCoverage) (reject : ImpossibleSix)
    (exclude : TenCatalogueConclusion.Exclusions) : Erdos132.TenDeletionGeometry.NineClassification :=
  CanonicalInduction.nine_known roots reject exclude CanonicalComplete.model
    CanonicalComplete.six CanonicalComplete.seven CanonicalComplete.eight

end Erdos132.Coverage.CanonicalNineAssembly
#print axioms Erdos132.Coverage.CanonicalNineAssembly.nine
