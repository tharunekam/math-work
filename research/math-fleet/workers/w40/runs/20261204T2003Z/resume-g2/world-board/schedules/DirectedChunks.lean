import DirectedBlocks

namespace W40DirectedWorlds
open W40PackedBoard

theorem applyRows_append (read : Nat → List Lit) (mask : Nat) (xs ys : List (Nat × Nat)) (b : Board) :
    applyRows read mask (xs ++ ys) b = applyRows read mask ys (applyRows read mask xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons row xs ih =>
    cases row
    exact ih _

theorem bits_length (base count word : Nat) : (W40Joint.bits base count word).length ≤ count := by
  induction count generalizing word with
  | zero => exact Nat.le_refl _
  | succ count ih =>
    unfold W40Joint.bits
    split
    · simp
    · simpa only [List.length_cons] using Nat.succ_le_succ (ih (word &&& (word-1)))

theorem withDirections_length (xs : List Nat) (packed : Nat) : (withDirections xs packed).length = xs.length := by
  induction xs generalizing packed with
  | nil => rfl
  | cons _ xs ih => simp only [withDirections,List.length_cons,ih]

theorem page_length (wave page : Nat) : (directedBlock wave page).length ≤ 256 := by
  unfold directedBlock
  rw [withDirections_length]
  exact bits_length .. 

theorem page_halves (wave page : Nat) :
    let rows := directedBlock wave page
    (rows.drop 0).take 128 ++ (rows.drop 128).take 128 = rows := by
  dsimp only
  let rows := directedBlock wave page
  have len := page_length wave page
  have tail : (rows.drop 128).length ≤ 128 := by
    simp only [rows,List.length_drop]
    omega
  rw [List.drop_zero,List.take_of_length_le tail,List.take_append_drop]
end W40DirectedWorlds
#print axioms W40DirectedWorlds.page_halves
