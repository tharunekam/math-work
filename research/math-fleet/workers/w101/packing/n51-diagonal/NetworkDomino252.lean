/-! A 252-square domino layout gives a 504-square with 40 distinct oblongs.
The source graph is order 20, row 10 in the archived imperfect squared-square
data from Stuart Anderson's Squaring.net tables. The final coordinates have
independent integer-cell verification. Kernel verification is pending. -/

namespace W101Network252
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 185) (single : ∀ k : Fin 185, (row k).group = 0)
    (hb : Bounds 184 A (fun _ => 251) row)
    (hs : Separated 184 A row) (ha : (∑ k ∈ A, k * (k+1)) = 504 * 504) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 185 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 504) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {3, 4, 11, 12, 15, 16, 21, 22, 27, 28, 33, 34, 35, 36, 43, 44, 49, 50, 59, 60, 61, 62, 63, 64, 71, 72, 79, 80, 87, 88, 95, 96, 111, 112, 115, 116, 135, 136, 183, 184}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 364, 314, false⟩
  | 4 => ⟨0, 364, 317, true⟩
  | 11 => ⟨0, 176, 280, false⟩
  | 12 => ⟨0, 176, 291, true⟩
  | 15 => ⟨0, 160, 272, false⟩
  | 16 => ⟨0, 160, 287, true⟩
  | 21 => ⟨0, 424, 322, true⟩
  | 22 => ⟨0, 445, 322, false⟩
  | 27 => ⟨0, 160, 304, false⟩
  | 28 => ⟨0, 160, 331, true⟩
  | 33 => ⟨0, 300, 280, true⟩
  | 34 => ⟨0, 333, 280, false⟩
  | 35 => ⟨0, 468, 272, false⟩
  | 36 => ⟨0, 468, 307, true⟩
  | 43 => ⟨0, 116, 272, false⟩
  | 44 => ⟨0, 116, 315, true⟩
  | 49 => ⟨0, 368, 272, true⟩
  | 50 => ⟨0, 417, 272, false⟩
  | 59 => ⟨0, 364, 322, false⟩
  | 60 => ⟨0, 364, 381, true⟩
  | 61 => ⟨0, 300, 442, true⟩
  | 62 => ⟨0, 361, 442, false⟩
  | 63 => ⟨0, 300, 314, false⟩
  | 64 => ⟨0, 300, 377, true⟩
  | 71 => ⟨0, 116, 360, false⟩
  | 72 => ⟨0, 116, 431, true⟩
  | 79 => ⟨0, 424, 344, false⟩
  | 80 => ⟨0, 424, 423, true⟩
  | 87 => ⟨0, 0, 184, true⟩
  | 88 => ⟨0, 87, 184, false⟩
  | 95 => ⟨0, 176, 184, true⟩
  | 96 => ⟨0, 271, 184, false⟩
  | 111 => ⟨0, 188, 280, false⟩
  | 112 => ⟨0, 188, 391, true⟩
  | 115 => ⟨0, 0, 272, false⟩
  | 116 => ⟨0, 0, 387, true⟩
  | 135 => ⟨0, 368, 0, false⟩
  | 136 => ⟨0, 368, 135, true⟩
  | 183 => ⟨0, 0, 0, true⟩
  | 184 => ⟨0, 183, 0, false⟩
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
end W101Network252
