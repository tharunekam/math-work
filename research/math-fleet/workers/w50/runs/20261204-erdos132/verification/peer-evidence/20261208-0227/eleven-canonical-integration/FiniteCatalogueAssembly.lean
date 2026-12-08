import EarlyGeometryApplied
import ProjectionUniversal
import TenCatalogueConclusion

namespace Erdos132.FiniteCatalogueAssembly

open Erdos132.PlanarGram Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.JoinCatalogue
open OMA.S_erdos_132 (rareDistances)

/-- The universal certificate enumerates the same recoloured nine-site
graph as the geometric profile reindexer, with the same catalogue rules. -/
theorem join_of_tables (ds : List Data) (checked : ds.all okay = true)
    (covers : ∀ i : Id, sites i = 6 → ReducedExcluded.excluded i = false → ∃ d ∈ ds, d.root = i)
    (complete : ∀ d ∈ ds, ProjectionUniversal.Complete d) : ProfileGeometry.JoinCoverage := by
  intro i hi allowed t
  exact ProjectionUniversal.classify_all ds checked covers complete i hi allowed t

/-- The actual four-to-five and five-to-six tables and selected geometric
exclusions discharge the initial conditions. The only remaining assumptions
concern the table of six-site extensions to nine sites. -/
theorem nine_ten_of_tables (ds : List Data) (checked : ds.all okay = true)
    (covers : ∀ i : Id, sites i = 6 → ReducedExcluded.excluded i = false → ∃ d ∈ ds, d.root = i)
    (complete : ∀ d ∈ ds, ProjectionUniversal.Complete d) :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) := by
  have join := join_of_tables ds checked covers complete
  have roots : ProfileGeometry.RootCoverage := EarlyGeometry.six_site_root
  have exclusions : TenCatalogueConclusion.Exclusions := AlgebraicCatalogue.excluded_unrealizable
  constructor
  · exact NineCatalogueConclusion.nine_sites roots join exclusions
  · intro A size
    exact ⟨TenCatalogueConclusion.five_distances (TenCatalogueConclusion.classification roots join exclusions) A size,
      TenCatalogueConclusion.ten_sites roots join exclusions A size⟩

end Erdos132.FiniteCatalogueAssembly

#print axioms Erdos132.FiniteCatalogueAssembly.join_of_tables
#print axioms Erdos132.FiniteCatalogueAssembly.nine_ten_of_tables
