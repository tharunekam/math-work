/-! A 328-square domino layout gives a 656-square with 40 distinct oblongs.
The source graph is order 20, row 9 in the archived imperfect squared-square
data from Stuart Anderson's Squaring.net tables. The final coordinates have
independent integer-cell verification. Kernel verification is pending. -/

namespace W101Network328B
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 197) (single : ∀ k : Fin 197, (row k).group = 0)
    (hb : Bounds 196 A (fun _ => 327) row)
    (hs : Separated 196 A row) (ha : (∑ k ∈ A, k * (k+1)) = 656 * 656) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 197 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 656) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {23, 24, 27, 28, 35, 36, 53, 54, 55, 56, 59, 60, 63, 64, 79, 80, 81, 82, 83, 84, 95, 96, 103, 104, 109, 110, 119, 120, 123, 124, 127, 128, 135, 136, 137, 138, 155, 156, 195, 196}

private def row : ℕ → Entry 0
  | 23 => ⟨0, 296, 252, true⟩
  | 24 => ⟨0, 319, 252, false⟩
  | 27 => ⟨0, 82, 380, false⟩
  | 28 => ⟨0, 82, 407, true⟩
  | 35 => ⟨0, 344, 536, true⟩
  | 36 => ⟨0, 379, 536, false⟩
  | 53 => ⟨0, 82, 272, false⟩
  | 54 => ⟨0, 82, 325, true⟩
  | 55 => ⟨0, 296, 196, true⟩
  | 56 => ⟨0, 351, 196, false⟩
  | 59 => ⟨0, 408, 196, true⟩
  | 60 => ⟨0, 467, 196, false⟩
  | 63 => ⟨0, 344, 252, false⟩
  | 64 => ⟨0, 344, 315, true⟩
  | 79 => ⟨0, 136, 196, true⟩
  | 80 => ⟨0, 215, 196, false⟩
  | 81 => ⟨0, 0, 272, false⟩
  | 82 => ⟨0, 0, 353, true⟩
  | 83 => ⟨0, 248, 572, true⟩
  | 84 => ⟨0, 331, 572, false⟩
  | 95 => ⟨0, 248, 380, false⟩
  | 96 => ⟨0, 248, 475, true⟩
  | 103 => ⟨0, 136, 276, true⟩
  | 104 => ⟨0, 239, 276, false⟩
  | 109 => ⟨0, 0, 436, false⟩
  | 110 => ⟨0, 0, 545, true⟩
  | 119 => ⟨0, 416, 536, true⟩
  | 120 => ⟨0, 535, 536, false⟩
  | 123 => ⟨0, 408, 256, true⟩
  | 124 => ⟨0, 531, 256, false⟩
  | 127 => ⟨0, 528, 0, false⟩
  | 128 => ⟨0, 528, 127, true⟩
  | 135 => ⟨0, 0, 0, false⟩
  | 136 => ⟨0, 0, 135, true⟩
  | 137 => ⟨0, 110, 380, false⟩
  | 138 => ⟨0, 110, 517, true⟩
  | 155 => ⟨0, 344, 380, true⟩
  | 156 => ⟨0, 499, 380, false⟩
  | 195 => ⟨0, 136, 0, true⟩
  | 196 => ⟨0, 331, 0, false⟩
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
end W101Network328B
