import Mathlib

namespace W64.PairPalette

/-- List coloring of a finite set of pair supports by repeated deletion.  The
    relation is the intersection conflict of two distinct supports; `fallback`
    only describes the formal value of the total coloring outside the family. -/
theorem color_of_peeling {E K : Type*} [DecidableEq E] [DecidableEq K]
    (F : Finset E) (L : E → Finset K) (R : E → E → Prop)
    [DecidableRel R] (hsym : ∀ ⦃i j⦄, R i j → R j i) (hirr : ∀ x, ¬ R x x)
    (fallback : K)
    (peel : ∀ S ⊆ F, S.Nonempty → ∃ e ∈ S, (S.filter (R e)).card < (L e).card) :
    ∃ c : E → K, (∀ e ∈ F, c e ∈ L e) ∧
      ∀ e ∈ F, ∀ f ∈ F, R e f → c e ≠ c f := by
  classical
  suffices run : ∀ S : Finset E, S ⊆ F →
      ∃ c : E → K, (∀ e ∈ S, c e ∈ L e) ∧
        ∀ e ∈ S, ∀ f ∈ S, R e f → c e ≠ c f by
    exact run F (fun _ h => h)
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  by_cases hne : S.Nonempty
  · obtain ⟨e, he, hlt⟩ := peel S hS hne
    obtain ⟨c, hc, hproper⟩ :=
      ih (S.erase e) (Finset.erase_ssubset he) (fun _ h => hS (Finset.mem_of_mem_erase h))
    have hcard : ((S.filter (R e)).image c).card < (L e).card :=
      lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨k, hk, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hneigh : ∀ y ∈ S, R e y → c y ≠ k := by
      intro y hy hr hcy
      exact hfresh (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,hr⟩,hcy⟩)
    refine ⟨fun x => if x = e then k else c x, ?_, ?_⟩
    · intro x hx
      by_cases xe : x = e
      · subst x
        simpa using hk
      · simpa [xe] using hc x (Finset.mem_erase.mpr ⟨xe, hx⟩)
    · intro x hx y hy hr
      by_cases xe : x = e
      · subst x
        have ye : y ≠ e := fun H => hirr e (H ▸ hr)
        simpa [ye] using (hneigh y hy hr).symm
      · by_cases ye : y = e
        · subst y
          simpa [xe] using hneigh x hx (hsym hr)
        · simpa [xe, ye] using
            hproper x (Finset.mem_erase.mpr ⟨xe, hx⟩)
              y (Finset.mem_erase.mpr ⟨ye, hy⟩) hr
  · refine ⟨fun _ => fallback, ?_, ?_⟩
    · intro x hx
      exact (hne ⟨x, hx⟩).elim
    · intro x hx
      exact (hne ⟨x, hx⟩).elim

end W64.PairPalette
