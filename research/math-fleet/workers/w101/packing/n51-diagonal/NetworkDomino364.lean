/-! A 364-square domino layout gives a 728-square with 40 distinct oblongs.
The source graph is order 20, row 49 in the archived imperfect squared-square
data from Stuart Anderson's Squaring.net tables. The final coordinates have
independent integer-cell verification. Kernel verification is pending. -/

namespace W101Network364
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 247) (single : ∀ k : Fin 247, (row k).group = 0)
    (hb : Bounds 246 A (fun _ => 363) row)
    (hs : Separated 246 A row) (ha : (∑ k ∈ A, k * (k+1)) = 728 * 728) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 247 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 728) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {5, 6, 13, 14, 21, 22, 23, 24, 31, 32, 33, 34, 39, 40, 45, 46, 51, 52, 57, 58, 65, 66, 73, 74, 93, 94, 127, 128, 137, 138, 159, 160, 161, 162, 171, 172, 235, 236, 245, 246}

private def row : ℕ → Entry 0
  | 5 => ⟨0, 538, 440, false⟩
  | 6 => ⟨0, 538, 445, true⟩
  | 13 => ⟨0, 472, 340, false⟩
  | 14 => ⟨0, 472, 353, true⟩
  | 21 => ⟨0, 544, 408, false⟩
  | 22 => ⟨0, 544, 429, true⟩
  | 23 => ⟨0, 472, 316, true⟩
  | 24 => ⟨0, 495, 316, false⟩
  | 31 => ⟨0, 480, 408, true⟩
  | 32 => ⟨0, 511, 408, false⟩
  | 33 => ⟨0, 486, 340, false⟩
  | 34 => ⟨0, 486, 373, true⟩
  | 39 => ⟨0, 406, 368, true⟩
  | 40 => ⟨0, 445, 368, false⟩
  | 45 => ⟨0, 520, 316, false⟩
  | 46 => ⟨0, 520, 361, true⟩
  | 51 => ⟨0, 538, 452, false⟩
  | 52 => ⟨0, 538, 503, true⟩
  | 57 => ⟨0, 480, 440, false⟩
  | 58 => ⟨0, 480, 497, true⟩
  | 65 => ⟨0, 406, 236, false⟩
  | 66 => ⟨0, 406, 301, true⟩
  | 73 => ⟨0, 406, 408, false⟩
  | 74 => ⟨0, 406, 481, true⟩
  | 93 => ⟨0, 472, 128, false⟩
  | 94 => ⟨0, 472, 221, true⟩
  | 127 => ⟨0, 472, 0, true⟩
  | 128 => ⟨0, 599, 0, false⟩
  | 137 => ⟨0, 590, 452, false⟩
  | 138 => ⟨0, 590, 589, true⟩
  | 159 => ⟨0, 246, 236, false⟩
  | 160 => ⟨0, 246, 395, true⟩
  | 161 => ⟨0, 566, 128, false⟩
  | 162 => ⟨0, 566, 289, true⟩
  | 171 => ⟨0, 246, 556, true⟩
  | 172 => ⟨0, 417, 556, false⟩
  | 235 => ⟨0, 0, 0, true⟩
  | 236 => ⟨0, 235, 0, false⟩
  | 245 => ⟨0, 0, 236, false⟩
  | 246 => ⟨0, 0, 481, true⟩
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
end W101Network364
