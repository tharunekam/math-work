import RadialOccupancy
import RotationSignatureRarity

namespace Erdos132.RadialOccupancy

open Finset Erdos132.RotationRadialPalettes
open Erdos132.TemplatePlacement (place)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

noncomputable def lower (A B : Finset ℂ) : ℕ :=
  let weight := max (A.card*(levels B).card) (B.card*(levels A).card)
  if Disjoint (levels A) (levels B) then weight else (weight+1)/2

theorem lower_signatures (A B : Finset ℂ) (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) :
    lower A B ≤ (Erdos132.GenericRotationSpectrum.signatures A B).card := by
  classical
  by_cases apart : Disjoint (levels A) (levels B)
  · simpa only [lower,if_pos apart] using max_occupancy_disjoint A B ha hb apart
  · simp only [lower,if_neg apart]
    have bound := max_occupancy A B ha hb
    omega

/-- Arbitrarily many sites may occupy a radial level. Each site is used in
each opposite radial level, with the possible endpoint exchange charged twice. -/
theorem generic_rare (A B : Finset ℂ) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (ha : ∀ a∈A,a≠0) (hb : ∀ b∈B,b≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → ∀ c : ℂ,
      let S := place c 1 A ∪ place c u B
      lower A B ≤ (rareDistances S).card ∧ lower A B ≤ (rareDistances (S∪{chart c})).card := by
  obtain ⟨E,regular⟩ := RotationSignatureRarity.invariant_bound A B nonA nonB ha hb
  have bound := lower_signatures A B ha hb
  refine ⟨E,?_⟩
  intro u unit outside c
  obtain ⟨plain,center⟩ := regular u unit outside c
  exact ⟨bound.trans plain,bound.trans center⟩

end Erdos132.RadialOccupancy

#print axioms Erdos132.RadialOccupancy.lower_signatures
#print axioms Erdos132.RadialOccupancy.generic_rare
