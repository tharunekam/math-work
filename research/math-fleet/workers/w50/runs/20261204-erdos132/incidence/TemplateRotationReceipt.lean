import GenericTemplateRarity

namespace Erdos132.TemplateRotationReceipt

open Finset
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.TemplatePlacement (place)
open OMA.S_erdos_132 (rareDistances)

/-- Half the total size of the templates is a uniform lower bound, with
either choice about including the common center. -/
theorem half (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      A.card+B.card ≤ 2*(rareDistances S).card ∧
      A.card+B.card ≤ 2*(rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,_,outside⟩ := GenericTemplateRarity.generic A B nonA nonB ha hb
  refine ⟨E,?_⟩
  intro u unit ok c
  obtain ⟨_,_,plain,center⟩ := outside u unit ok c
  have a := le_max_left A.card B.card
  have b := le_max_right A.card B.card
  dsimp only at plain center ⊢
  omega

end Erdos132.TemplateRotationReceipt
#print axioms Erdos132.TemplateRotationReceipt.half
