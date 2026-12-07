import CircleMomentRarity
import PinnedIncidences

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem ordered_eq_twice (A : Finset Plane) (d : ℝ) :
    ordered A d = 2 * pairMultiplicity A d :=
  PinnedIncidences.twice_multiplicity A d

/-- The row-count convention, including the requirement that a length occurs,
agrees with the canonical definition using unordered pairs. -/
theorem rare_eq_canonical (A : Finset Plane) : rare A = rareDistances A := by
  classical
  ext d
  change d ∈ (lengths A).filter (fun t => ordered A t < 2 * (A.card + 1)) ↔
    d ∈ (lengths A).filter (fun t => 1 ≤ pairMultiplicity A t ∧ pairMultiplicity A t ≤ A.card)
  simp only [mem_filter]
  have count := ordered_eq_twice A d
  constructor
  · rintro ⟨realized, upper⟩
    obtain ⟨p, member, equation⟩ := mem_image.mp realized
    have occurs : 0 < ordered A d := Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨member, equation⟩⟩
    exact ⟨mem_image.mpr ⟨p, member, equation⟩, by omega, by omega⟩
  · rintro ⟨realized, _, upper⟩
    exact ⟨realized, by omega⟩

/-- This obstruction also applies to base sets outside the circle class. -/
theorem two_of_frequent_degree (C : Finset Plane) (many : 5 ≤ C.card) (v : Plane) (absent : v ∉ C)
    (bounds : ∀ d ∈ lengths (insert v C), (insert v C).card < pairMultiplicity (insert v C) d →
      row C v d ≤ 2 ∧ ∀ a ∈ C, row C a d ≤ 2) : 2 ≤ (rareDistances (insert v C)).card := by
  rw [← rare_eq_canonical]
  apply two_of_degree_bounds C many v absent
  intro d realized popular
  apply bounds d realized
  have count := ordered_eq_twice (insert v C) d
  rw [card_insert_of_notMem absent]
  omega

theorem circle_and_one_canonical (C : Finset Plane) (many : 6 ≤ C.card) (o : Plane)
    (r : ℝ) (positive : 0 < r) (shell : ∀ x ∈ C, dist x o = r)
    (v : Plane) (absent : v ∉ C) : 2 ≤ (rareDistances (insert v C)).card := by
  rw [← rare_eq_canonical]
  exact circle_and_one C many o r positive shell v absent

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.rare_eq_canonical
#print axioms Erdos132.CircleRowMoments.two_of_frequent_degree
#print axioms Erdos132.CircleRowMoments.circle_and_one_canonical
