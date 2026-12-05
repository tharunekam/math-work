import PaletteInsertion

open Finset

namespace Erdos19Packing

/-- A mobile blocker in a noncolorable family meets a member of every old
    color. The representatives have distinct colors, so are distinct lines. -/
theorem forced_hits_mobile {n : ℕ} (K : Finset (Finset (Fin n)))
    (x y : Finset (Fin n)) (c : Finset (Fin n) → Fin n)
    (hx : x ∈ K) (hy : y ∈ K.erase x) (yn : y.Nonempty)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (uniqueBlocker : ∀ A ∈ K, A ≠ x → A ≠ y → c A = c y → Disjoint x A)
    (bad : ¬ ∃ d : K → Fin n, ∀ A B : K, A ≠ B →
      (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    (∀ i : Fin n, ∃ A ∈ K.erase x, c A = i ∧ (y ∩ A).Nonempty) ∧
      n ≤ ((K.erase x).filter (fun A => (y ∩ A).Nonempty)).card := by
  classical
  have hit (i : Fin n) : ∃ A ∈ K.erase x, c A = i ∧ (y ∩ A).Nonempty := by
    by_contra none
    apply bad
    apply fill_mobile_deletion_color K x y c hx (mem_erase.mp hy).2
      (mem_erase.mp hy).1.symm yn old uniqueBlocker i
    intro A hA ax col
    by_contra meet
    exact none ⟨A, mem_erase.mpr ⟨ax, hA⟩, col, not_disjoint_iff_nonempty_inter.mp meet⟩
  let T := (K.erase x).filter (fun A => (y ∩ A).Nonempty)
  have covered : (univ : Finset (Fin n)) ⊆ T.image c := by
    intro i hi
    obtain ⟨A, hA, hcol, hyA⟩ := hit i
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hyA⟩, hcol⟩
  have size : (univ : Finset (Fin n)).card ≤ T.card :=
    (card_le_card covered).trans card_image_le
  exact ⟨hit, by simpa only [card_univ, Fintype.card_fin] using size⟩

end Erdos19Packing
