import FleetHelpers.ColourExtension
import FleetHelpers.MaximalColourWords

namespace FleetHelpers.ColourExtension

open FleetHelpers.SaturatedTemplate

universe u
variable {α : Type u} {A : α → α → α → Prop}

def repeated (A : α → α → α → Prop) (x y : α) : Prop := A x x y

def ordinary (A : α → α → α → Prop) (x y z : α) : Prop :=
  A x y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem switchFirst (s : Symmetry A) {a b c d : α}
    (h : Tetra A a b c d) : Tetra A b a c d :=
  ⟨s.first h.1, s.first h.2.1, h.2.2.2, h.2.2.1⟩

private theorem switchMiddle (s : Symmetry A) {a b c d : α}
    (h : Tetra A a b c d) : Tetra A a c b d :=
  ⟨s.last h.1, h.2.2.1, h.2.1, s.first h.2.2.2⟩

private theorem switchLast (s : Symmetry A) {a b c d : α}
    (h : Tetra A a b c d) : Tetra A a b d c :=
  ⟨h.2.1, h.1, s.last h.2.2.1, s.last h.2.2.2⟩

private theorem coincident (s : Symmetry A) (v : Valid (repeated A) (ordinary A))
    {a b c : α} (h : Tetra A a a b c) : False := by
  by_cases ab : a = b
  · subst b
    exact v.noOpposite a a h.1 h.1
  by_cases ac : a = c
  · subst c
    exact v.noOpposite a a h.2.1 h.2.1
  by_cases bc : b = c
  · subst c
    exact v.noOpposite a b h.1 (s.last (s.first h.2.2.1))
  exact v.noFork a b c ⟨h.2.2.1, ab, ac, bc⟩ h.1 h.2.1

/-- Tetrahedron-freeness on all words, including repetitions, is exactly
orientation, absence of outgoing forks on ordinary faces, and ordinary
tetrahedron-freeness. The ordinary relation keeps only distinct colours. -/
theorem valid_iff_free (s : Symmetry A) : Valid (repeated A) (ordinary A) ↔ Free A := by
  constructor
  · intro v a b c d h
    by_cases ab : a = b
    · subst b
      exact coincident s v h
    by_cases ac : a = c
    · subst c
      exact coincident s v (switchMiddle s h)
    by_cases ad : a = d
    · subst d
      exact coincident s v (switchMiddle s (switchLast s h))
    by_cases bc : b = c
    · subst c
      exact coincident s v (switchMiddle s (switchFirst s h))
    by_cases bd : b = d
    · subst d
      exact coincident s v (switchMiddle s (switchFirst s (switchLast s h)))
    by_cases cd : c = d
    · subst d
      exact coincident s v (switchMiddle s (switchLast s (switchFirst s (switchMiddle s h))))
    exact v.noTetrahedron a b c d ⟨h.1, ab, ac, bc⟩ ⟨h.2.1, ab, ad, bd⟩
      ⟨h.2.2.1, ac, ad, cd⟩ ⟨h.2.2.2, bc, bd, cd⟩
  · intro free
    let R := rawRule s free
    exact ⟨R.oriented, fun a b c h hab hac => R.fan_free a b c hab hac h.1,
      fun a b c d h₁ h₂ h₃ h₄ => free a b c d ⟨h₁.1, h₂.1, h₃.1, h₄.1⟩⟩

end FleetHelpers.ColourExtension
