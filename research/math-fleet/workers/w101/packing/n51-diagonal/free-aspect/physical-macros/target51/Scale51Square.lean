namespace W101Scale51Square
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 103) (single : ∀ k : Fin 103, (row k).group = 0)
    (hb : Bounds 102 A (fun _ => 101) row)
    (hs : Separated 102 A row) (ha : (∑ k ∈ A, k * (k+1)) = 204 * 204) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 103 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 204) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 29, 30, 31, 32, 39, 40, 49, 50, 51, 52, 101, 102}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 52, 100, false⟩
  | 2 => ⟨0, 52, 101, true⟩
  | 5 => ⟨0, 64, 192, false⟩
  | 6 => ⟨0, 64, 197, true⟩
  | 7 => ⟨0, 54, 124, true⟩
  | 8 => ⟨0, 61, 124, false⟩
  | 11 => ⟨0, 40, 192, true⟩
  | 12 => ⟨0, 51, 192, false⟩
  | 13 => ⟨0, 40, 104, false⟩
  | 14 => ⟨0, 40, 117, true⟩
  | 15 => ⟨0, 70, 188, true⟩
  | 16 => ⟨0, 85, 188, false⟩
  | 19 => ⟨0, 0, 184, true⟩
  | 20 => ⟨0, 19, 184, false⟩
  | 23 => ⟨0, 54, 100, true⟩
  | 24 => ⟨0, 77, 100, false⟩
  | 29 => ⟨0, 40, 132, false⟩
  | 30 => ⟨0, 40, 161, true⟩
  | 31 => ⟨0, 70, 124, false⟩
  | 32 => ⟨0, 70, 155, true⟩
  | 39 => ⟨0, 0, 104, false⟩
  | 40 => ⟨0, 0, 143, true⟩
  | 49 => ⟨0, 52, 0, false⟩
  | 50 => ⟨0, 52, 49, true⟩
  | 51 => ⟨0, 0, 0, false⟩
  | 52 => ⟨0, 0, 51, true⟩
  | 101 => ⟨0, 102, 0, false⟩
  | 102 => ⟨0, 102, 101, true⟩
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
end W101Scale51Square
