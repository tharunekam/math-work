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


private theorem mirror_cell {s y h j : Nat} (inside : y + h ≤ s) (cell : j < s) :
    (y ≤ s - 1 - j ∧ s - 1 - j < y + h) ↔
    (s - (y+h) ≤ j ∧ j < s - (y+h) + h) := by
  omega

/-- The same obstruction applies on the high-coordinate edge, by reflecting
cell indices and the rectangle origins. -/
theorem smallest_away_from_top
    (active : Nat → Prop) (x y w h : Nat → Nat) (s k : Nat)
    (member : active k) (width_pos : 0 < w k) (height_pos : 0 < h k)
    (taller_board : h k < s)
    (fits : ∀ t, active t → x t + w t ≤ s ∧ y t + h t ≤ s)
    (covers : ∀ i, i < s → ∀ j, j < s → ∃ t, Cell active x y w h t i j)
    (unique : ∀ {i j t u}, Cell active x y w h t i j → Cell active x y w h u i j → t = u)
    (larger : ∀ t, active t → t ≠ k → w k < w t ∧ h k < h t) :
    y k + h k < s := by
  let reflected (t : Nat) := s - (y t + h t)
  have flip {i j t} (small : j < s) :
      Cell active x y w h t i (s - 1 - j) ↔ Cell active x reflected w h t i j := by
    constructor
    · intro p
      have pair := (mirror_cell (fits t p.mem).2 small).mp ⟨p.below, p.above⟩
      exact ⟨p.mem, p.left, p.right, pair.1, pair.2⟩
    · intro p
      have pair := (mirror_cell (fits t p.mem).2 small).mpr ⟨p.below, p.above⟩
      exact ⟨p.mem, p.left, p.right, pair.1, pair.2⟩
  have cover' : ∀ i, i < s → ∀ j, j < s → ∃ t, Cell active x reflected w h t i j := by
    intro i hi j hj
    obtain ⟨t, p⟩ := covers i hi (s-1-j) (by omega)
    exact ⟨t, (flip hj).mp p⟩
  have unique' : ∀ {i j t u}, Cell active x reflected w h t i j →
      Cell active x reflected w h u i j → t = u := by
    intro i j t u a b
    have within := (fits t a.mem).2
    have end_tile := a.above
    dsimp [reflected] at end_tile
    have small : j < s := by omega
    exact unique ((flip small).mpr a) ((flip small).mpr b)
  have positive := smallest_away_from_bottom active x reflected w h s k member width_pos
    height_pos taller_board (fun t ht => (fits t ht).1) cover' unique' larger
  dsimp [reflected] at positive
  omega

/-- If every other tile is strictly larger in width and height, all four
edges of the distinguished tile are internal to the square. -/
theorem smallest_interior
    (active : Nat → Prop) (x y w h : Nat → Nat) (s k : Nat)
    (member : active k) (width_pos : 0 < w k) (height_pos : 0 < h k)
    (wide_board : w k < s) (tall_board : h k < s)
    (fits : ∀ t, active t → x t + w t ≤ s ∧ y t + h t ≤ s)
    (covers : ∀ i, i < s → ∀ j, j < s → ∃ t, Cell active x y w h t i j)
    (unique : ∀ {i j t u}, Cell active x y w h t i j → Cell active x y w h u i j → t = u)
    (larger : ∀ t, active t → t ≠ k → w k < w t ∧ h k < h t) :
    0 < x k ∧ x k + w k < s ∧ 0 < y k ∧ y k + h k < s := by
  have transpose {i j t} : Cell active x y w h t i j ↔ Cell active y x h w t j i :=
    ⟨fun p => ⟨p.mem, p.below, p.above, p.left, p.right⟩,
     fun p => ⟨p.mem, p.below, p.above, p.left, p.right⟩⟩
  have cover' : ∀ i, i < s → ∀ j, j < s → ∃ t, Cell active y x h w t i j := by
    intro i hi j hj
    obtain ⟨t, p⟩ := covers j hj i hi
    exact ⟨t, transpose.mp p⟩
  have unique' : ∀ {i j t u}, Cell active y x h w t i j →
      Cell active y x h w u i j → t = u :=
    fun a b => unique (transpose.mpr a) (transpose.mpr b)
  have flipped := fun t mem ne => And.symm (larger t mem ne)
  exact ⟨smallest_away_from_bottom active y x h w s k member height_pos width_pos wide_board
           (fun t ht => (fits t ht).2) cover' unique' flipped,
         smallest_away_from_top active y x h w s k member height_pos width_pos wide_board
           (fun t ht => And.symm (fits t ht)) cover' unique' flipped,
         smallest_away_from_bottom active x y w h s k member width_pos height_pos tall_board
           (fun t ht => (fits t ht).1) covers unique larger,
         smallest_away_from_top active x y w h s k member width_pos height_pos tall_board
           fits covers unique larger⟩

end OblongGeometry
