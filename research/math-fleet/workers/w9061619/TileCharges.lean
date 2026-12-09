import SignedWeights

namespace PentominoSigned
open OMA.S_oeis_a214294

private def shift (i j : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (i + p.1, j + p.2)

private theorem shift_injective (i j : ℕ) : Function.Injective (shift i j) := by
  intro p q h
  exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
    (Nat.add_left_cancel (congrArg Prod.snd h))

private theorem translate_tile (i j a b : ℕ) :
    vCells i j a b = (vCells 0 0 a b).image (shift i j) := by
  simp [vCells, Finset.image_union, Finset.image_image, Function.comp_def, shift]

/-- Only the starting row modulo three and column modulo two affect the row charge. -/
private theorem row_table :
    ∀ (u : Fin 3) (v : Fin 2) (a b : Fin 2) (k : Fin 3),
      (∑ p ∈ vCells 0 0 a.val b.val, rowWeight k (shift u.val v.val p)) =
        paritySign v.val := by
  decide +kernel

theorem tile_row_weight (i j a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (k : Fin 3) :
    weight (rowWeight k) (vCells i j a b) = paritySign j := by
  let u : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  let v : Fin 2 := ⟨j % 2, Nat.mod_lt _ (by decide)⟩
  have small :
      (∑ p ∈ vCells 0 0 a b, rowWeight k (shift u.val v.val p)) = paritySign v.val :=
    row_table u v ⟨a, by omega⟩ ⟨b, by omega⟩ k
  unfold weight
  rw [translate_tile i j a b, Finset.sum_image (shift_injective i j).injOn]
  calc
    _ = (∑ p ∈ vCells 0 0 a b, rowWeight k (shift u.val v.val p)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [shift, rowWeight, paritySign, u, v, Nat.mod_add_mod, Nat.mod_mod]
    _ = paritySign v.val := small
    _ = paritySign j := by
      simp only [paritySign, v, Nat.mod_mod]

private theorem transpose_tile (i j a b : ℕ) :
    (vCells i j a b).image Prod.swap = vCells j i b a := by
  simp [vCells, Finset.image_union, Finset.image_image, Function.comp_def, Finset.union_comm]

theorem tile_col_weight (i j a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (k : Fin 3) :
    weight (colWeight k) (vCells i j a b) = paritySign i := by
  have swap_inj : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := by
    intro p q h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have row := tile_row_weight j i b a hb ha k
  rw [← transpose_tile i j a b] at row
  unfold weight at row ⊢
  rw [Finset.sum_image swap_inj.injOn] at row
  exact row

#print axioms tile_row_weight
#print axioms tile_col_weight
end PentominoSigned
