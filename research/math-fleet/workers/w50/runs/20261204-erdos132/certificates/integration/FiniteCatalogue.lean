import EarlyGeometryApplied
import ProjectionExhaustive
import TenCatalogueConclusion
import SmallCardinalities

namespace Erdos132.FiniteCatalogue

open Erdos132.PlanarGram Erdos132.Coverage
open OMA.S_erdos_132 (rareDistances)

private theorem joined : ProfileGeometry.JoinCoverage := ProjectionExhaustive.exhaustive
private theorem rooted : ProfileGeometry.RootCoverage := EarlyGeometry.six_site_root
private theorem excluded : TenCatalogueConclusion.Exclusions := AlgebraicCatalogue.excluded_unrealizable

/-- Nine sites realize at least two rare distances under the official
unordered-pair convention. -/
theorem nine_sites (A : Finset Plane) (size : A.card = 9) : 2 ≤ (rareDistances A).card :=
  NineCatalogueConclusion.nine_sites rooted joined excluded A size

/-- Ten distinct planar sites have at least five ordinary distances and
at least two rare distances. -/
theorem ten_sites (A : Finset Plane) (size : A.card = 10) :
    5 ≤ (NineTenReduction.spectrum A).card ∧ 2 ≤ (rareDistances A).card :=
  ⟨TenCatalogueConclusion.five_distances (TenCatalogueConclusion.classification rooted joined excluded) A size,
   TenCatalogueConclusion.ten_sites rooted joined excluded A size⟩

theorem five_through_ten (A : Finset Plane) (lo : 5 ≤ A.card) (hi : A.card ≤ 10) :
    2 ≤ (rareDistances A).card := by
  have sizes : A.card ≤ 8 ∨ A.card=9 ∨ A.card=10 := by omega
  rcases sizes with small | nine | ten
  · exact SmallCardinalities.five_through_eight A lo small
  · exact nine_sites A nine
  · exact (ten_sites A ten).2

end Erdos132.FiniteCatalogue

#print axioms Erdos132.FiniteCatalogue.nine_sites
#print axioms Erdos132.FiniteCatalogue.ten_sites
#print axioms Erdos132.FiniteCatalogue.five_through_ten
