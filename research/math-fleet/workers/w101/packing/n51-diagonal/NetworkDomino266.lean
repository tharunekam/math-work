/-! A 266-square domino layout gives a 532-square with 40 distinct oblongs.
The source graph is order 20, row 41 in the archived imperfect squared-square
data from Stuart Anderson's Squaring.net tables. The final coordinates have
independent integer-cell verification. Kernel verification is pending. -/

namespace W101Network266
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 199) (single : ∀ k : Fin 199, (row k).group = 0)
    (hb : Bounds 198 A (fun _ => 265) row)
    (hs : Separated 198 A row) (ha : (∑ k ∈ A, k * (k+1)) = 532 * 532) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 199 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 532) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {3, 4, 13, 14, 15, 16, 19, 20, 21, 22, 25, 26, 35, 36, 43, 44, 47, 48, 49, 50, 53, 54, 57, 58, 71, 72, 73, 74, 79, 80, 101, 102, 129, 130, 135, 136, 151, 152, 197, 198}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 432, 170, false⟩
  | 4 => ⟨0, 432, 173, true⟩
  | 13 => ⟨0, 272, 256, false⟩
  | 14 => ⟨0, 272, 269, true⟩
  | 15 => ⟨0, 416, 170, false⟩
  | 16 => ⟨0, 416, 185, true⟩
  | 19 => ⟨0, 416, 130, false⟩
  | 20 => ⟨0, 416, 149, true⟩
  | 21 => ⟨0, 300, 328, false⟩
  | 22 => ⟨0, 300, 349, true⟩
  | 25 => ⟨0, 380, 202, true⟩
  | 26 => ⟨0, 405, 202, false⟩
  | 35 => ⟨0, 286, 256, false⟩
  | 36 => ⟨0, 286, 291, true⟩
  | 43 => ⟨0, 198, 284, true⟩
  | 44 => ⟨0, 241, 284, false⟩
  | 47 => ⟨0, 436, 130, true⟩
  | 48 => ⟨0, 483, 130, false⟩
  | 49 => ⟨0, 432, 178, true⟩
  | 50 => ⟨0, 481, 178, false⟩
  | 53 => ⟨0, 272, 202, true⟩
  | 54 => ⟨0, 325, 202, false⟩
  | 57 => ⟨0, 322, 256, false⟩
  | 58 => ⟨0, 322, 313, true⟩
  | 71 => ⟨0, 272, 130, true⟩
  | 72 => ⟨0, 343, 130, false⟩
  | 73 => ⟨0, 198, 136, false⟩
  | 74 => ⟨0, 198, 209, true⟩
  | 79 => ⟨0, 300, 372, false⟩
  | 80 => ⟨0, 300, 451, true⟩
  | 101 => ⟨0, 198, 328, false⟩
  | 102 => ⟨0, 198, 429, true⟩
  | 129 => ⟨0, 272, 0, true⟩
  | 130 => ⟨0, 401, 0, false⟩
  | 135 => ⟨0, 0, 0, true⟩
  | 136 => ⟨0, 135, 0, false⟩
  | 151 => ⟨0, 380, 228, false⟩
  | 152 => ⟨0, 380, 379, true⟩
  | 197 => ⟨0, 0, 136, false⟩
  | 198 => ⟨0, 0, 333, true⟩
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
end W101Network266
