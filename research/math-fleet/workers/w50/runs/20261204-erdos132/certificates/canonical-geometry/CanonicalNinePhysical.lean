module
public import CanonicalNineVerifiedRanges
public import NineClassifiedDistances
public section

namespace Erdos132.Coverage.CanonicalNineVerifiedRanges

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- With the ordered numerical certificates incorporated, only the geometric
six-site coverage and the geometric rejections enter the physical result. -/
theorem nine_and_ten (roots : ProfileGeometry.RootCoverage) (reject : CanonicalNineInterface.ImpossibleSix)
    (exclude : TenCatalogueConclusion.Exclusions) :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  NineClassifiedDistances.nine_and_ten (classify roots reject exclude)

end Erdos132.Coverage.CanonicalNineVerifiedRanges
#print axioms Erdos132.Coverage.CanonicalNineVerifiedRanges.nine_and_ten
