module
public import ProfileReindex
public import ProjectionUniversal
public section

namespace Erdos132.Coverage.ProfileTableBridge

open Erdos132.Coverage.Catalogue Erdos132.Coverage.JoinCatalogue
open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileReindex
open Erdos132.Coverage.ProjectionFinish Erdos132.Coverage.ReducedExcluded

/-- Reindexing keeps the six original coordinates at the front of the nine-site graph. -/
theorem old_eq (a : Fin 6) : old a = a.castSucc.castSucc.castSucc := rfl

/-- The neighbourhood reconstruction and the finite classifier describe the same graph. -/
theorem ambient_eq_full (parent : Nat) (t : TriangleJoin.Triple) :
    ambient parent t = full parent t := rfl

/-- The certified finite tables supply the exact pure proposition used by the planar reduction. -/
theorem join_of_tables (ds : List Data) (checked : ds.all okay = true)
    (covers : ∀ i : Id, sites i = 6 → excluded i = false → ∃ d ∈ ds, d.root = i)
    (complete : ∀ d ∈ ds, ProjectionUniversal.Complete d) :
    ∀ i : Id, sites i = 6 → excluded i = false → ∀ t : TriangleJoin.Triple,
      ∃ j : Id, (excluded j = true ∨ kept j = true ∧ sites j = 9) ∧
        Embeds (model (sites j) (codes j)) (full (codes i) t) := by
  intro i six allowed t
  exact ProjectionUniversal.classify_all ds checked covers complete i six allowed t

end Erdos132.Coverage.ProfileTableBridge

#print axioms Erdos132.Coverage.ProfileTableBridge.old_eq
#print axioms Erdos132.Coverage.ProfileTableBridge.ambient_eq_full
#print axioms Erdos132.Coverage.ProfileTableBridge.join_of_tables
