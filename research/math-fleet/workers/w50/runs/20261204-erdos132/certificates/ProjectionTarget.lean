module
public import ProjectionCell
public section
namespace Erdos132.Coverage.ProjectionCovered
open Erdos132.Coverage Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProfileOrbit

@[expose] def extensions (pair : Bool) (parent x y : Nat) (c : Fin 4) : Cell :=
  ⟨6,pair,parent,if pair then x else y,y,c,0⟩

@[expose] def Forbidden {m : Nat} (G : Graph m) : Prop :=
  ∃ j : Catalogue.Id, ReducedExcluded.excluded j=true ∧ Embeds
      (model (Catalogue.sites j) (Catalogue.codes j)) G

theorem lift_forbidden {m n : Nat} {H : Graph m} {G : Graph n}
    (small : Forbidden H) (within : Embeds H G) : Forbidden G := by
  obtain ⟨j,ex,hit⟩ := small
  exact ⟨j,ex,compose hit within⟩

end Erdos132.Coverage.ProjectionCovered
#print axioms Erdos132.Coverage.ProjectionCovered.lift_forbidden
