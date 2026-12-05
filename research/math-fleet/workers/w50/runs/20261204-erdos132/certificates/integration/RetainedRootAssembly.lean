import EarlyGeometryApplied
import RetainedRootGeometry

namespace Erdos132.RetainedRootAssembly

open Erdos132.PlanarGram Erdos132.Coverage
open OMA.S_erdos_132 (rareDistances)

abbrev ImpossibleRoots := RetainedRootGeometry.ImpossibleRoots
abbrev RetainedJoins := RetainedRootGeometry.RetainedJoins

theorem realized_join (reject : ImpossibleRoots) (joins : RetainedJoins) :
    ProfileGeometry.RealizedJoinCoverage :=
  RetainedRootGeometry.realized_join reject joins

theorem classify (reject : ImpossibleRoots) (joins : RetainedJoins) :
    TenDeletionGeometry.NineClassification :=
  RetainedRootGeometry.classify EarlyGeometry.six_site_root AlgebraicCatalogue.excluded_unrealizable
    reject joins

theorem nine_and_ten (reject : ImpossibleRoots) (joins : RetainedJoins) :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  RetainedRootGeometry.nine_and_ten EarlyGeometry.six_site_root AlgebraicCatalogue.excluded_unrealizable
    reject joins

end Erdos132.RetainedRootAssembly

#print axioms Erdos132.RetainedRootAssembly.nine_and_ten
