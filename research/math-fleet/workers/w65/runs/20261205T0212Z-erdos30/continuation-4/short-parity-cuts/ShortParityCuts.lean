import Mathlib

/-! Abstract finite parity and packing lemmas for the short-gap obstruction. -/

namespace W65.ShortParityCuts

/-- In two triangles with two colors, prohibiting a simultaneously
monochromatic edge forces a simultaneously bichromatic edge. -/
theorem triangle_forces_bichromatic (a b c u v w : Bool)
    (hab : ¬ (a = b ∧ u = v))
    (hac : ¬ (a = c ∧ u = w))
    (hbc : ¬ (b = c ∧ v = w)) :
    (a ≠ b ∧ u ≠ v) ∨ (a ≠ c ∧ u ≠ w) ∨ (b ≠ c ∧ v ≠ w) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> simp_all

/-- A disjoint family of finite certificates, each containing a missing
row of the ambient set, forces at least one distinct missing row per certificate. -/
theorem card_le_missing (C : Finset (Finset ℕ)) (R : Finset ℕ)
    (missing : ℕ → Prop) [DecidablePred missing]
    (disj : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s t)
    (h : ∀ s ∈ C, ∃ r ∈ s, r ∈ R ∧ missing r) :
    C.card ≤ (R.filter missing).card := by
  classical
  let f : Finset ℕ → ℕ := fun s => if hs : s ∈ C then Classical.choose (h s hs) else 0
  have hf (s : Finset ℕ) (hs : s ∈ C) : f s ∈ s ∧ f s ∈ R ∧ missing (f s) := by
    simpa only [f, dif_pos hs] using (Classical.choose_spec (h s hs))
  have hinj : Set.InjOn f (C : Set (Finset ℕ)) := by
    intro s hs t ht he
    by_contra hne
    have hd := disj s (Finset.mem_coe.mp hs) t (Finset.mem_coe.mp ht) hne
    have hst : f s ∈ t := by
      rw [he]
      exact (hf t (Finset.mem_coe.mp ht)).1
    exact Finset.disjoint_left.mp hd (hf s (Finset.mem_coe.mp hs)).1 hst
  have hsub : C.image f ⊆ R.filter missing := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr (hf s hs).2
  calc
    C.card = (C.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (R.filter missing).card := Finset.card_le_card hsub

#print axioms triangle_forces_bichromatic
#print axioms card_le_missing

end W65.ShortParityCuts
