module
public import CanonicalNineInterface
import CanonicalComplete
public section
namespace Erdos132.Coverage.CanonicalNineVerifiedRanges

/-- Four-distance planar nine-site classification after the six-site and incompatibility
theorems, with all ordered extension ranges supplied by their checked finite proofs. -/
theorem classify (roots : ProfileGeometry.RootCoverage) (reject : CanonicalNineInterface.ImpossibleSix)
    (exclude : TenCatalogueConclusion.Exclusions) : Erdos132.TenDeletionGeometry.NineClassification :=
  CanonicalNineInterface.nine roots reject exclude
    CanonicalComplete.model CanonicalComplete.six CanonicalComplete.seven CanonicalComplete.eight

end Erdos132.Coverage.CanonicalNineVerifiedRanges
#print axioms Erdos132.Coverage.CanonicalNineVerifiedRanges.classify
