import Init

namespace W101.PartialStripes

/-- Signed sums available from a list of stripe weights. -/
def Signed : List Int → Int → Prop
  | [], z => z = 0
  | w :: ws, z => Signed ws (z - w) ∨ Signed ws (z + w)

/-- Each free oblong chooses one of the two axes and one stripe sign. -/
def Axial : List Int → Int → Int → Prop
  | [], x, y => x = 0 ∧ y = 0
  | w :: ws, x, y =>
    Axial ws (x - w) y ∨ Axial ws (x + w) y ∨
    Axial ws x (y - w) ∨ Axial ws x (y + w)

private theorem fourChoices (a b c d : Prop) :
    (a ∧ c) ∨ (b ∧ d) ∨ (a ∧ d) ∨ (b ∧ c) ↔ (a ∨ b) ∧ (c ∨ d) := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨Or.inl h.1, Or.inl h.2⟩
    · exact ⟨Or.inr h.1, Or.inr h.2⟩
    · exact ⟨Or.inl h.1, Or.inr h.2⟩
    · exact ⟨Or.inr h.1, Or.inl h.2⟩
  · rintro ⟨hab, hcd⟩
    rcases hab with ha | hb
    · rcases hcd with hc | hd
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hd⟩))
    · rcases hcd with hc | hd
      · exact Or.inr (Or.inr (Or.inr ⟨hb, hc⟩))
      · exact Or.inr (Or.inl ⟨hb, hd⟩)

/-- On the coordinates x+y and x-y, a free axial choice gives two
independent signs. This equivalence preserves every integer weight. -/
theorem axial_iff (ws : List Int) (x y : Int) :
    Axial ws x y ↔ Signed ws (x + y) ∧ Signed ws (x - y) := by
  induction ws generalizing x y with
  | nil =>
    change (x = 0 ∧ y = 0) ↔ (x + y = 0 ∧ x - y = 0)
    omega
  | cons w ws ih =>
    have h₁ : x - w + y = x + y - w := by omega
    have h₂ : x - w - y = x - y - w := by omega
    have h₃ : x + w + y = x + y + w := by omega
    have h₄ : x + w - y = x - y + w := by omega
    have h₅ : x + (y - w) = x + y - w := by omega
    have h₆ : x - (y - w) = x - y + w := by omega
    have h₇ : x + (y + w) = x + y + w := by omega
    have h₈ : x - (y + w) = x - y - w := by omega
    simp only [Axial, Signed, ih, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    exact fourChoices _ _ _ _

/-- Horizontal orientations with unknown signs contribute c. A fixed vertical
charge d is completable at the level of stripe charges precisely when the
two independent signed-sum conditions on the remaining oblongs both hold. -/
theorem partial_criterion (fixedX free : List Int) (d : Int) :
    (∃ c, Signed fixedX c ∧ Axial free (-c) (-d)) ↔
      ∃ c, Signed fixedX c ∧ Signed free (-c - d) ∧ Signed free (-c + d) := by
  constructor
  · rintro ⟨c, hc, hf⟩
    have pair := (axial_iff free (-c) (-d)).mp hf
    refine ⟨c, hc, ?_, ?_⟩
    · rw [show -c - d = -c + -d by omega]
      exact pair.1
    · rw [show -c + d = -c - -d by omega]
      exact pair.2
  · rintro ⟨c, hc, hp, hm⟩
    refine ⟨c, hc, (axial_iff free (-c) (-d)).mpr ⟨?_, ?_⟩⟩
    · rw [show -c + -d = -c - d by omega]
      exact hp
    · rw [show -c - -d = -c + d by omega]
      exact hm

#print axioms axial_iff
#print axioms partial_criterion
end W101.PartialStripes
