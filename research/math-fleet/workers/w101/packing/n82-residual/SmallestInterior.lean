import Std

/-! A rectangle strictly smaller in both dimensions than every other tile
cannot lie on the bottom edge of an exactly tiled square taller than it. -/

namespace OblongGeometry

structure Cell (active : Nat → Prop) (x y w h : Nat → Nat) (k i j : Nat) : Prop where
  mem : active k
  left : x k ≤ i
  right : i < x k + w k
  below : y k ≤ j
  above : j < y k + h k

theorem smallest_away_from_bottom
    (active : Nat → Prop) (x y w h : Nat → Nat) (s k : Nat)
    (member : active k) (width_pos : 0 < w k) (height_pos : 0 < h k)
    (taller_board : h k < s)
    (fits : ∀ t, active t → x t + w t ≤ s)
    (covers : ∀ i, i < s → ∀ j, j < s → ∃ t, Cell active x y w h t i j)
    (unique : ∀ {i j t u}, Cell active x y w h t i j → Cell active x y w h u i j → t = u)
    (larger : ∀ t, active t → t ≠ k → w k < w t ∧ h k < h t) :
    0 < y k := by
  apply Nat.pos_of_ne_zero
  intro bottom
  have inside := fits k member
  obtain ⟨t, top⟩ := covers (x k) (by omega) (h k) taller_board
  have distinct : t ≠ k := by
    intro same
    subst t
    have := top.above
    omega
  obtain ⟨wide, _⟩ := larger t top.mem distinct
  have starts : y t = h k := by
    have below := top.below
    apply Decidable.byContradiction
    intro off
    have common₁ : Cell active x y w h t (x k) (h k - 1) :=
      ⟨top.mem, top.left, top.right, by omega, by have := top.above; omega⟩
    have common₂ : Cell active x y w h k (x k) (h k - 1) :=
      ⟨member, Nat.le_refl _, by omega, by omega, by omega⟩
    exact distinct (unique common₁ common₂)
  have protrudes : ∃ i, x t ≤ i ∧ i < x t + w t ∧ (i < x k ∨ x k + w k ≤ i) := by
    by_cases left : x t < x k
    · exact ⟨x t, Nat.le_refl _, by omega, Or.inl left⟩
    · exact ⟨x k + w k, by have := top.left; omega, by omega, Or.inr (Nat.le_refl _)⟩
  obtain ⟨i, li, ri, exterior⟩ := protrudes
  have limit := fits t top.mem
  obtain ⟨u, floor⟩ := covers i (by omega) 0 (by omega)
  have other : u ≠ k := by
    intro eq
    subst u
    have := floor.left
    have := floor.right
    omega
  have tall := (larger u floor.mem other).2
  have at_bottom : y u = 0 := by have := floor.below; omega
  have both₁ : Cell active x y w h t i (h k) := ⟨top.mem, li, ri, top.below, top.above⟩
  have both₂ : Cell active x y w h u i (h k) :=
    ⟨floor.mem, floor.left, floor.right, by omega, by omega⟩
  have eq := unique both₁ both₂
  subst u
  omega

end OblongGeometry
