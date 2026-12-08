import Init.Omega

namespace Erdos132.ChordAxisRigidity

/-- Equality of two unoriented differences of integral character vectors. -/
def SameChord {ι : Type} (a b c d : ι → Int) : Prop :=
  (∀ j, a j - b j = c j - d j) ∨ (∀ j, a j - b j = d j - c j)

/-- When both cross-chord identifications already hold in the free exponent
lattice, the two perpendicular bisectors already have the same character.
The vectors may have arbitrary rank, and the entire vectors share each sign. -/
theorem same_bisector {ι : Type} {a b c d : ι → Int} (hab : a ≠ b)
    (h₁ : SameChord a c d b) (h₂ : SameChord a d c b) :
    ∀ j, a j + b j = c j + d j := by
  rcases h₁ with h₁ | h₁
  · intro j
    have h := h₁ j
    omega
  rcases h₂ with h₂ | h₂
  · intro j
    have h := h₂ j
    omega
  exfalso
  apply hab
  funext j
  have hx := h₁ j
  have hy := h₂ j
  omega

/-- If no distinct formal chord labels have become equal after specialization,
the two observed cross-chord equalities of a common bisector lift to its
identity throughout the character chart. -/
theorem specialize {ι α T : Type} (v : α → ι → Int) (hue : α → α → T)
    (reflects : ∀ a b c d, hue a b = hue c d → SameChord (v a) (v b) (v c) (v d))
    {a b c d : α} (hab : v a ≠ v b)
    (h₁ : hue a c = hue d b) (h₂ : hue a d = hue c b) :
    ∀ j, v a j + v b j = v c j + v d j :=
  same_bisector hab (reflects _ _ _ _ h₁) (reflects _ _ _ _ h₂)

#print axioms same_bisector
#print axioms specialize

end Erdos132.ChordAxisRigidity
