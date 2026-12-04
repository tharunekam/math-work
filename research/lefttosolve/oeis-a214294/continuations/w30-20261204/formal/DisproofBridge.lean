import Mathlib

/-!
Conditional integration bridge for the exact registered OEIS A214294 definitions.
Copied definition source: upstream Git blob 8e6f47db25dce111b34a67c5e5c0c7e474202d37.
This file does not establish the side-33 upper bound. It has not yet been compiled.
-/

namespace OMA.S_oeis_a214294

/-- The V-pentomino inside the `3 X 3` block with top-left cell `(i, j)` whose corner is the
cell `(i + 2 * a, j + 2 * b)` of that block (`a, b ∈ {0, 1}`): the block's row through the
corner together with the block's column through the corner. -/
def vCells (i j a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 3).image (fun k => (i + 2 * a, j + k)) ∪
    (Finset.range 3).image (fun k => (i + k, j + 2 * b))

/-- The V-pentominoes that fit on the `n X n` board (cells `(r, c)` with `r, c < n`). -/
def placements (n : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {s | ∃ i j a b : ℕ, i + 3 ≤ n ∧ j + 3 ≤ n ∧ a ≤ 1 ∧ b ≤ 1 ∧ s = vCells i j a b}

/-- A packing of the `n X n` board: placements with pairwise disjoint cell sets. -/
def IsPacking (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ s ∈ F, s ∈ placements n) ∧ (F : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id

/-- A214294(n): the maximum number of V-pentominoes in a packing of the `n X n` board. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (ℕ × ℕ)), IsPacking n F ∧ F.card = k}

/-- The missing finite upper bound would disprove the full registered formula. -/
theorem disproof_of_side33_upper_bound (hbound : a 33 ≤ 214) :
    ¬ (∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5) := by
  intro h
  have h33 := h 33 (by norm_num)
  norm_num at h33
  omega

end OMA.S_oeis_a214294
