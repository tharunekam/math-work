import Mathlib

namespace Erdos132.InducedPalette

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Colors actually carried by ordered pairs of different sites. -/
def palette (f : α → α → β) (A : Finset α) : Finset β :=
  A.offDiag.image fun p => f p.1 p.2

/-- A cover touching every edge in T makes all T-colors disappear on the complement. -/
theorem outside_palette {f : α → α → β} {A B C : Finset α} {T : Finset β}
    (sub : B ⊆ A \ C)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    palette f B ⊆ palette f A \ T := by
  intro d hd
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
  obtain ⟨hxa,hxc⟩ := mem_sdiff.mp (sub hx)
  obtain ⟨hya,hyc⟩ := mem_sdiff.mp (sub hy)
  apply mem_sdiff.mpr
  constructor
  · exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hxa,hya,hne⟩, rfl⟩
  · intro hT
    exact (hit x hxa y hya hne hT).elim hxc hyc

/-- If every n-subset requires more than q colors, any collection of colors whose
removal would leave at most q must have a cover of more than |A|-n sites. -/
theorem cover_lower {f : α → α → β} {A C : Finset α} {T : Finset β} {n q : ℕ}
    (rich : ∀ B ⊆ A, B.card = n → q < (palette f B).card)
    (inside : T ⊆ palette f A) (few : (palette f A).card ≤ T.card+q)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    A.card < C.card+n := by
  by_contra! hn
  have size : n ≤ (A \ C).card := by
    have bound := Finset.le_card_sdiff C A
    omega
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq size
  have sub : B ⊆ A := fun x hx => (mem_sdiff.mp (hB hx)).1
  have required := rich B sub hcard
  have upper := Finset.card_le_card (outside_palette hB hit)
  rw [Finset.card_sdiff_of_subset inside] at upper
  omega

/-- The 8-site core theorem at nineteen forces a 12-vertex cover for three colors. -/
theorem eight_at_nineteen {f : α → α → β} {A C : Finset α} {T : Finset β}
    (n : A.card=19) (k : (palette f A).card=9) (t : T.card=3)
    (rich : ∀ B ⊆ A, B.card=8 → 6 < (palette f B).card)
    (inside : T ⊆ palette f A)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    12 ≤ C.card := by
  have h := cover_lower rich inside (by omega) hit
  omega

/-- The 12-site core theorem at nineteen forces an 8-vertex cover for two colors. -/
theorem twelve_at_nineteen {f : α → α → β} {A C : Finset α} {T : Finset β}
    (n : A.card=19) (k : (palette f A).card=9) (t : T.card=2)
    (rich : ∀ B ⊆ A, B.card=12 → 7 < (palette f B).card)
    (inside : T ⊆ palette f A)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    8 ≤ C.card := by
  have h := cover_lower rich inside (by omega) hit
  omega

/-- The 11-site core theorem at nineteen forces a 9-vertex cover for two colors. -/
theorem eleven_at_nineteen {f : α → α → β} {A C : Finset α} {T : Finset β}
    (n : A.card=19) (k : (palette f A).card=9) (t : T.card=2)
    (rich : ∀ B ⊆ A, B.card=11 → 7 < (palette f B).card)
    (inside : T ⊆ palette f A)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    9 ≤ C.card := by
  have h := cover_lower rich inside (by omega) hit
  omega

/-- The 16-site core theorem at nineteen forces a 4-vertex cover for one color. -/
theorem sixteen_at_nineteen {f : α → α → β} {A C : Finset α} {T : Finset β}
    (n : A.card=19) (k : (palette f A).card=9) (t : T.card=1)
    (rich : ∀ B ⊆ A, B.card=16 → 8 < (palette f B).card)
    (inside : T ⊆ palette f A)
    (hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y ∈ T → x ∈ C ∨ y ∈ C) :
    4 ≤ C.card := by
  have h := cover_lower rich inside (by omega) hit
  omega

#print axioms eleven_at_nineteen
#print axioms sixteen_at_nineteen
#print axioms outside_palette
#print axioms cover_lower
#print axioms eight_at_nineteen
#print axioms twelve_at_nineteen

end Erdos132.InducedPalette
