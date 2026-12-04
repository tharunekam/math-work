import Mathlib.Data.Finset.Card

/-! Counting the fresh squared lengths forced by the spokes of an axial point. -/
namespace PrimeGridPalette
variable {α : Type*} [DecidableEq α]

/-- A bound on all distances and one possible chord overlap force the fresh
spokes to exhaust the complement of the old chord set. -/
theorem freshExhausts (c s d : Finset α) (m : ℕ)
    (hc : c ⊆ d) (hs : s ⊆ d) (hC : c.card = m)
    (hS : s.card = m+1) (hI : (c ∩ s).card ≤ 1) (hD : d.card ≤ 2*m) :
    s \ c = d \ c := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.sdiff_subset_sdiff hs (by rfl)
  · have hu := Finset.card_union_add_card_inter c s
    have hul := Finset.card_le_card (Finset.union_subset hc hs)
    have hsc := Finset.card_sdiff_add_card s c
    rw [Finset.union_comm s c] at hsc
    have hdc := Finset.card_sdiff_add_card_eq_card hc
    omega

/-- Disjoint palettes of old chords from two full rings are impossible under
the stated saturation: at least m-1 chord lengths would have to be shared. -/
theorem oldOverlap (a b s d : Finset α) (m : ℕ)
    (ha : a ⊆ d) (hb : b ⊆ d) (hs : s ⊆ d)
    (hA : a.card = m) (hB : b.card = m) (hS : s.card = m+1)
    (hAI : (a ∩ s).card ≤ 1) (hBI : (b ∩ s).card ≤ 1) (hD : d.card ≤ 2*m) :
    m ≤ (a ∩ b).card + 1 := by
  have ea : a \ s = d \ s := by
    apply Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff ha (by rfl))
    have hu := Finset.card_union_add_card_inter a s
    have hul := Finset.card_le_card (Finset.union_subset ha hs)
    have hsc := Finset.card_sdiff_add_card a s
    have hdc := Finset.card_sdiff_add_card_eq_card hs
    omega
  have eb : b \ s = d \ s := by
    apply Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff hb (by rfl))
    have hu := Finset.card_union_add_card_inter b s
    have hul := Finset.card_le_card (Finset.union_subset hb hs)
    have hsc := Finset.card_sdiff_add_card b s
    have hdc := Finset.card_sdiff_add_card_eq_card hs
    omega
  have hsub : a \ s ⊆ a ∩ b := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp ((ea.trans eb.symm) ▸ hx : x ∈ b \ s)).1⟩
  have hle := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter a s
  have hsc := Finset.card_sdiff_add_card a s
  omega

#print axioms freshExhausts
#print axioms oldOverlap
end PrimeGridPalette
