import CrossingPeelCriterion
import CrossingFourCycle
import RectanglePeeling

open Finset

namespace W64.PairPalette

/-- A family of crossing pairs has a proper list coloring for any precoloring of
the heavy supports. There is no bound on the number of pairs. -/
theorem color_all_crossing_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ P, crossing B C e) :
    ∃ g : Finset (Fin n) → Fin n, (∀ e ∈ P, g e ∈ supportList H c e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → g e ≠ g f := by
  classical
  let R (e f : Finset (Fin n)) := e ≠ f ∧ (e ∩ f).Nonempty
  have symm : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b h
    exact ⟨h.1.symm, by simpa only [inter_comm] using h.2⟩
  have irr : ∀ e, ¬ R e e := fun _ h => h.1 rfl
  have properPeel := proper_crossing_peel P H c pair large linear hB hC cross
  suffices colored : ∃ g : Finset (Fin n) → Fin n, (∀ e ∈ P, g e ∈ supportList H c e) ∧
      ∀ e ∈ P, ∀ f ∈ P, R e f → g e ≠ g f by
    obtain ⟨g, allowed, good⟩ := colored
    exact ⟨g, allowed, fun e he f hf ne hit => good e he f hf ⟨ne, hit⟩⟩
  by_cases complete : Disjoint B C ∧ ∀ u ∈ B, ∀ v ∈ C, ({u,v} : Finset (Fin n)) ∈ P
  · obtain ⟨edge, inj, inP, ac, bd, neighbors⟩ :=
      exists_crossing_four_cycle P B C complete.1 (by have := large B hB; omega)
        (by have := large C hC; omega) complete.2
    apply color_around_rectangle P (supportList H c) R symm irr (c ∅) edge inj inP
      (fun h => ac h.2) (fun h => bd h.2) properPeel
    intro i
    obtain ⟨j, k, jk, ij, ik, hj, hk⟩ := neighbors i
    have onCycle (t : Fin 4) : edge t ∈ univ.image edge :=
      mem_image.mpr ⟨t, mem_univ _, rfl⟩
    have away := two_neighbors_removed P (univ.image edge) (R (edge i))
      (inj.ne jk) (inP j) (inP k) (onCycle j) (onCycle k)
      (show R (edge i) (edge j) from ⟨inj.ne ij, hj⟩)
      (show R (edge i) (edge k) from ⟨inj.ne ik, hk⟩)
    exact away.trans (crossing_conflict_card_le_list P H c pair large linear hB hC cross (inP i))
  · apply color_of_peeling P (supportList H c) R symm irr (c ∅)
    intro S sub nonempty
    by_cases equal : S = P
    · subst S
      exact (crossing_peel_or_rectangle P H c pair large linear hB hC cross nonempty).resolve_right complete
    · exact properPeel S sub equal nonempty

end W64.PairPalette
