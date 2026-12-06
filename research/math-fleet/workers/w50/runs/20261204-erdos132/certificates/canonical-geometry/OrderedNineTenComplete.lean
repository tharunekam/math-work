import CanonicalNinePhysical
import EarlyGeometryApplied
import AllSixRootObstructions

namespace Erdos132.OrderedNineTenComplete

open Erdos132.Coverage Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- The rooted six-, seven- and eight-site extension ranges exhaust the realized nine-site patterns. -/
theorem classify : TenDeletionGeometry.NineClassification :=
  CanonicalNineVerifiedRanges.classify EarlyGeometry.six_site_root
    SixForbidden.all_impossible AlgebraicCatalogue.excluded_unrealizable

/-- The physical frequency statements follow with every ordered and geometric premise discharged. -/
theorem nine_and_ten :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  CanonicalNineVerifiedRanges.nine_and_ten EarlyGeometry.six_site_root
    SixForbidden.all_impossible AlgebraicCatalogue.excluded_unrealizable

end Erdos132.OrderedNineTenComplete

#print axioms Erdos132.OrderedNineTenComplete.classify
#print axioms Erdos132.OrderedNineTenComplete.nine_and_ten
