import RadialPaletteOverlap
import RotationSignatureRarity

namespace Erdos132.RadialPaletteRarity

open Finset Erdos132.RotationRadialPalettes
open Erdos132.TemplatePlacement (place)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Half the product of the numbers of occupied radial levels, rounded upward,
counts rare distances after generic rotation, with or without the common center. -/
theorem half_product (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      ((levels A).card*(levels B).card+1)/2 ≤ (rareDistances S).card ∧
      ((levels A).card*(levels B).card+1)/2 ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,regular⟩ := RotationSignatureRarity.invariant_bound A B nonA nonB ha hb
  have base := product_le_twice A B
  refine ⟨E,?_⟩
  intro u unit outside c
  obtain ⟨plain,center⟩ := regular u unit outside c
  exact ⟨by omega,by omega⟩

/-- No loss of a factor of two when the two radial palettes are disjoint.
Every occupied radial level may have any number of sites. -/
theorem disjoint_product (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) (apart : Disjoint (levels A) (levels B)) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      (levels A).card*(levels B).card ≤ (rareDistances S).card ∧
      (levels A).card*(levels B).card ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,regular⟩ := RotationSignatureRarity.invariant_bound A B nonA nonB ha hb
  have base := product_le_of_disjoint A B apart
  refine ⟨E,?_⟩
  intro u unit outside c
  obtain ⟨plain,center⟩ := regular u unit outside c
  exact ⟨base.trans plain,base.trans center⟩

/-- With h radial levels shared by the templates, the exact unavoidable
loss from indexing by unordered levels is choose(h,2). -/
theorem shared_levels (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      let lower := (levels A).card*(levels B).card-((levels A) ∩ (levels B)).card.choose 2
      lower ≤ (rareDistances S).card ∧ lower ≤ (rareDistances (S ∪ {chart c})).card := by
  obtain ⟨E,regular⟩ := RotationSignatureRarity.invariant_bound A B nonA nonB ha hb
  have lower := overlap_bound A B
  refine ⟨E,?_⟩
  intro u unit outside c
  obtain ⟨plain,center⟩ := regular u unit outside c
  exact ⟨lower.trans plain,lower.trans center⟩

end Erdos132.RadialPaletteRarity

#print axioms Erdos132.RadialPaletteRarity.half_product
#print axioms Erdos132.RadialPaletteRarity.disjoint_product
#print axioms Erdos132.RadialPaletteRarity.shared_levels
