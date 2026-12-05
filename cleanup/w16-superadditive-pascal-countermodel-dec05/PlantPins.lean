import Mathlib.Data.Finset.Card

namespace Erdos77PlantPins

variable {V : Type*} [DecidableEq V]

/-- Paint exactly the distinct pairs internal to P red. -/
def plant (P : Finset V) (e : V → V → Bool) (x y : V) : Bool :=
  if x ∈ P ∧ y ∈ P ∧ x ≠ y then true else e x y

/-- Eligible common neighbors, with both pin sets excluded. -/
noncomputable def mixed (vertices red blue : Finset V) (e : V → V → Bool) :
    Finset V := by
  classical
  exact vertices.filter (fun v => v ∉ red ∧ v ∉ blue ∧
    (∀ u ∈ red, e u v = true) ∧ (∀ u ∈ blue, e u v = false))

theorem plant_off (P : Finset V) (e : V → V → Bool) (x y : V) (hy : y ∉ P) :
    plant P e x y = e x y := by
  simp [plant, hy]

theorem plant_symm (P : Finset V) (e : V → V → Bool)
    (hs : ∀ x y, e x y = e y x) (x y : V) :
    plant P e x y = plant P e y x := by
  by_cases h : x ∈ P ∧ y ∈ P ∧ x ≠ y
  · have hr : y ∈ P ∧ x ∈ P ∧ y ≠ x := ⟨h.2.1, h.1, Ne.symm h.2.2⟩
    simp [plant, h, hr]
  · have hr : ¬ (y ∈ P ∧ x ∈ P ∧ y ≠ x) :=
      fun h' => h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩
    simp only [plant, if_neg h, if_neg hr, hs x y]

theorem plant_diag (P : Finset V) (e : V → V → Bool)
    (he : ∀ x, e x x = false) (x : V) : plant P e x x = false := by
  simp [plant, he]

theorem plant_red (P : Finset V) (e : V → V → Bool) (x y : V)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : plant P e x y = true := by
  simp [plant, hx, hy, hne]

/-- The change can add only eligible vertices of the planted set. -/
theorem mixed_plant_subset (vertices red blue P : Finset V) (e : V → V → Bool) :
    mixed vertices red blue (plant P e) ⊆
      mixed vertices red blue e ∪ (P \ (red ∪ blue)) := by
  classical
  intro v hv
  apply Finset.mem_union.mpr
  by_cases hp : v ∈ P
  · right
    have hv' := hv
    simp only [mixed, Finset.mem_filter] at hv'
    exact Finset.mem_sdiff.mpr ⟨hp, by simp [hv'.2.1, hv'.2.2.1]⟩
  · left
    have hsame (u : V) : plant P e u v = e u v := plant_off P e u v hp
    simpa only [mixed, Finset.mem_filter, hsame] using hv

theorem mixed_plant_card (vertices red blue P : Finset V) (e : V → V → Bool) :
    (mixed vertices red blue (plant P e)).card ≤
      (mixed vertices red blue e).card + (P \ (red ∪ blue)).card := by
  exact (Finset.card_le_card (mixed_plant_subset vertices red blue P e)).trans
    (Finset.card_union_le _ _)

/-- Without a red pin in P, no previously false red requirement can become true. -/
theorem mixed_plant_subset_of_no_red_pin (vertices red blue P : Finset V)
    (e : V → V → Bool) (hR : ∀ u ∈ red, u ∉ P) :
    mixed vertices red blue (plant P e) ⊆ mixed vertices red blue e := by
  classical
  intro v hv
  simp only [mixed, Finset.mem_filter] at hv ⊢
  obtain ⟨hvU, hnr, hnb, hr, hb⟩ := hv
  refine ⟨hvU, hnr, hnb, ?_, ?_⟩
  · intro u hu
    simpa [plant, hR u hu] using hr u hu
  · intro u hu
    have hu' := hb u hu
    by_cases ht : u ∈ P ∧ v ∈ P ∧ u ≠ v
    · simp [plant, ht] at hu'
    · simpa [plant, ht] using hu'

/-- A blue pin inside P excludes every eligible planted vertex after planting. -/
theorem mixed_plant_subset_of_blue_pin (vertices red blue P : Finset V)
    (e : V → V → Bool) (hB : ∃ u ∈ blue, u ∈ P) :
    mixed vertices red blue (plant P e) ⊆ mixed vertices red blue e := by
  classical
  obtain ⟨u, huB, huP⟩ := hB
  intro v hv
  by_cases hp : v ∈ P
  · have hv' := hv
    simp only [mixed, Finset.mem_filter] at hv'
    have huv : u ≠ v := by
      intro he
      subst u
      exact hv'.2.2.1 huB
    have hf := hv'.2.2.2.2 u huB
    simp [plant, huP, hp, huv] at hf
  · have hsame (w : V) : plant P e w v = e w v := plant_off P e w v hp
    simpa only [mixed, Finset.mem_filter, hsame] using hv

#print axioms plant_off
#print axioms plant_symm
#print axioms plant_diag
#print axioms plant_red
#print axioms mixed_plant_subset
#print axioms mixed_plant_card
#print axioms mixed_plant_subset_of_no_red_pin
#print axioms mixed_plant_subset_of_blue_pin

end Erdos77PlantPins
