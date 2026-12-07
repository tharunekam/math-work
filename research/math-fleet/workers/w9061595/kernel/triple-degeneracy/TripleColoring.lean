import TripleOnly

namespace E19Density
open Finset

/-- An eleven-coloring for a linear triple packing on eleven points. -/
theorem color_triples (T : Family) (lin : Linear T) (three : ∀ e ∈ T, e.card = 3) :
    ∃ f : Block → Fin 11, ∀ e ∈ T, ∀ g ∈ T, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases h : T.Nonempty
    · obtain ⟨e,he,low⟩ := low_triple T h lin three
      have sub := Finset.erase_subset e T
      obtain ⟨f,valid⟩ := ih (T.erase e) (Finset.erase_ssubset he)
        (fun a ha b hb ne => lin a (sub ha) b (sub hb) ne)
        (fun a ha => three a (sub ha))
      let neighbors := (T.erase e).filter fun b => (e ∩ b).Nonempty
      have size : (neighbors.image f).card ≤ 10 :=
        le_trans Finset.card_image_le (show neighbors.card ≤ 10 from low)
      obtain ⟨c,_,available⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (neighbors.image f).card < (univ : Finset (Fin 11)).card by simp; omega)
      refine ⟨fun x => if x = e then c else f x,?_⟩
      have clean {a : Block} (ha : a ∈ T) (ne : a ≠ e) (meet : (e ∩ a).Nonempty) :
          c ≠ f a := by
        intro eq
        apply available
        rw [eq]
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,ha⟩,meet⟩,rfl⟩
      intro a ha b hb ne meet
      by_cases ae : a = e
      · subst a
        change (if e = e then c else f e) ≠ (if b = e then c else f b)
        rw [if_pos (rfl : e = e),if_neg ne.symm]
        exact clean hb ne.symm meet
      by_cases be : b = e
      · subst b
        rw [Finset.inter_comm] at meet
        change (if a = e then c else f a) ≠ (if e = e then c else f e)
        rw [if_neg ae,if_pos (rfl : e = e)]
        exact (clean ha ae meet).symm
      · simpa only [if_neg ae,if_neg be] using valid a (Finset.mem_erase.mpr ⟨ae,ha⟩) b
          (Finset.mem_erase.mpr ⟨be,hb⟩) ne meet
    · exact ⟨fun _ => 0,fun a ha => False.elim (h ⟨a,ha⟩)⟩

#print axioms color_triples
end E19Density
