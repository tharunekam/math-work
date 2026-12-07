import ElevenThirteenResiduals
import ExceptionalSeven5471
import ExceptionalSeven5483

namespace Erdos132.ElevenMaximalRoot
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
open OMA.S_erdos_132 (rareDistances)

/-- In a possible eleven-point counterexample every remaining maximum
diameter-free core has six sites and one of the eleven listed six-site words. -/
theorem two_rare_of_six_site_residuals
    (six : ∀ j : Id, Listed 6 j → Residual j → GlobalRootExcluded 6 (word 6 j))
    (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card := by
  refine two_rare_of_thirteen_residual_words ?_ A size
  intro n j listed residual
  by_cases small : n=6
  · subst n
    exact six j listed residual
  have rem : n=7 ∧ (j.val=5471 ∨ j.val=5483) := by
    unfold Listed at listed
    simp only [Residual,List.mem_cons,List.not_mem_nil,or_false] at residual
    omega
  obtain ⟨rfl,first|second⟩ := rem
  · have fixed : j=(⟨5471,by decide⟩ : Id) := Fin.ext first
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5471
  · have fixed : j=(⟨5483,by decide⟩ : Id) := Fin.ext second
    subst j
    exact Erdos132.FieldTables.Exceptional.maximum_excluded_5483

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.two_rare_of_six_site_residuals
