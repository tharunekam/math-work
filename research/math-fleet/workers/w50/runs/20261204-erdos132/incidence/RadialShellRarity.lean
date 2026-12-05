import RadialShellBudget
import RotationSignatureRarity

namespace Erdos132.RadialShellBudget

open Finset
open Erdos132.TemplatePlacement (place)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical BigOperators

/-- The sum of the shell occupancies survives as rare distance values for
every generic rotation of two templates, with or without their common pivot. -/
theorem generic_rare (A B : Finset ℂ) (memA : A.Nonempty) (memB : B.Nonempty)
    (nonA : ∀ a∈A,a≠0) (nonB : ∀ b∈B,b≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      (∑ z ∈ keys A B,weight A B z) ≤ (rareDistances S).card ∧
      (∑ z ∈ keys A B,weight A B z) ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,hE⟩ := RotationSignatureRarity.invariant_bound A B memA memB nonA nonB
  have bound := sum_le_signatures A B nonA nonB
  refine ⟨E,?_⟩
  intro u unit generic c
  obtain ⟨plain,center⟩ := hE u unit generic c
  exact ⟨bound.trans plain,bound.trans center⟩

end Erdos132.RadialShellBudget

#print axioms Erdos132.RadialShellBudget.generic_rare
