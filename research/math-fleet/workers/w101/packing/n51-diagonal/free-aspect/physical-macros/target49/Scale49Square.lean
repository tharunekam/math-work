namespace W101Scale49Square
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 99) (single : ∀ k : Fin 99, (row k).group = 0)
    (hb : Bounds 98 A (fun _ => 97) row)
    (hs : Separated 98 A row) (ha : (∑ k ∈ A, k * (k+1)) = 196 * 196) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 99 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 196) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 23, 24, 29, 30, 31, 32, 35, 36, 47, 48, 49, 50, 97, 98}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 172, false⟩
  | 2 => ⟨0, 48, 173, true⟩
  | 5 => ⟨0, 60, 60, false⟩
  | 6 => ⟨0, 60, 65, true⟩
  | 7 => ⟨0, 50, 72, true⟩
  | 8 => ⟨0, 57, 72, false⟩
  | 9 => ⟨0, 88, 176, false⟩
  | 10 => ⟨0, 88, 185, true⟩
  | 11 => ⟨0, 36, 60, true⟩
  | 12 => ⟨0, 47, 60, false⟩
  | 15 => ⟨0, 66, 64, true⟩
  | 16 => ⟨0, 81, 64, false⟩
  | 19 => ⟨0, 48, 176, true⟩
  | 20 => ⟨0, 67, 176, false⟩
  | 23 => ⟨0, 0, 172, true⟩
  | 24 => ⟨0, 23, 172, false⟩
  | 29 => ⟨0, 36, 0, false⟩
  | 30 => ⟨0, 36, 29, true⟩
  | 31 => ⟨0, 66, 0, false⟩
  | 32 => ⟨0, 66, 31, true⟩
  | 35 => ⟨0, 0, 0, false⟩
  | 36 => ⟨0, 0, 35, true⟩
  | 47 => ⟨0, 50, 80, false⟩
  | 48 => ⟨0, 50, 127, true⟩
  | 49 => ⟨0, 0, 72, false⟩
  | 50 => ⟨0, 0, 121, true⟩
  | 97 => ⟨0, 98, 0, false⟩
  | 98 => ⟨0, 98, 97, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end W101Scale49Square
