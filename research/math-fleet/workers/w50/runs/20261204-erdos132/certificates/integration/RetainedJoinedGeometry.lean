module
public import RetainedRootGeometry
public import RetainedSixPublicClassification

public section

namespace Erdos132.RetainedJoinedGeometry

open Erdos132.PlanarGram Erdos132.Coverage
open OMA.S_erdos_132 (rareDistances)

theorem checked_joins : RetainedRootGeometry.RetainedJoins :=
  RetainedSixPublicClassification.classify

theorem classify (roots : ProfileGeometry.RootCoverage) (exclude : TenCatalogueConclusion.Exclusions)
    (reject : RetainedRootGeometry.ImpossibleRoots) : TenDeletionGeometry.NineClassification :=
  RetainedRootGeometry.classify roots exclude reject checked_joins

theorem nine_and_ten (roots : ProfileGeometry.RootCoverage) (exclude : TenCatalogueConclusion.Exclusions)
    (reject : RetainedRootGeometry.ImpossibleRoots) :
    (∀ A : Finset Plane, A.card=9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card=10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  RetainedRootGeometry.nine_and_ten roots exclude reject checked_joins

end Erdos132.RetainedJoinedGeometry
#print axioms Erdos132.RetainedJoinedGeometry.checked_joins
#print axioms Erdos132.RetainedJoinedGeometry.classify
#print axioms Erdos132.RetainedJoinedGeometry.nine_and_ten
