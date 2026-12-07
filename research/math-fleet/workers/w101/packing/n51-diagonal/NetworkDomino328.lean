/-! A 328-square domino layout yields a 656-square with38 distinct oblongs.
The source is the archived order19 imperfect squared square, row25.
Repeated source scales are permitted in the electrical construction.
This certificate has distinct output labels. Kernel verification is pending. -/

namespace W101Network328
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 241) (single : ∀ k : Fin 241, (row k).group = 0)
    (hb : Bounds 240 A (fun _ => 327) row)
    (hs : Separated 240 A row) (ha : (∑ k ∈ A, k * (k+1)) = 656 * 656) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 241 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 656) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {7, 8, 15, 16, 37, 38, 39, 40, 43, 44, 47, 48, 51, 52, 55, 56, 63, 64, 65, 66, 73, 74, 83, 84, 101, 102, 123, 124, 127, 128, 151, 152, 163, 164, 175, 176, 239, 240}

private def row : ℕ → Entry 0
  | 7 => ⟨0, 492, 480, true⟩
  | 8 => ⟨0, 499, 480, false⟩
  | 15 => ⟨0, 352, 200, false⟩
  | 16 => ⟨0, 352, 215, true⟩
  | 37 => ⟨0, 376, 554, true⟩
  | 38 => ⟨0, 413, 554, false⟩
  | 39 => ⟨0, 368, 200, true⟩
  | 40 => ⟨0, 407, 200, false⟩
  | 43 => ⟨0, 448, 152, false⟩
  | 44 => ⟨0, 448, 195, true⟩
  | 47 => ⟨0, 352, 152, true⟩
  | 48 => ⟨0, 399, 152, false⟩
  | 51 => ⟨0, 324, 488, false⟩
  | 52 => ⟨0, 324, 539, true⟩
  | 55 => ⟨0, 240, 176, true⟩
  | 56 => ⟨0, 295, 176, false⟩
  | 63 => ⟨0, 324, 592, true⟩
  | 64 => ⟨0, 387, 592, false⟩
  | 65 => ⟨0, 376, 488, true⟩
  | 66 => ⟨0, 441, 488, false⟩
  | 73 => ⟨0, 508, 480, true⟩
  | 74 => ⟨0, 581, 480, false⟩
  | 83 => ⟨0, 240, 488, false⟩
  | 84 => ⟨0, 240, 571, true⟩
  | 101 => ⟨0, 452, 554, true⟩
  | 102 => ⟨0, 553, 554, false⟩
  | 123 => ⟨0, 368, 240, false⟩
  | 124 => ⟨0, 368, 363, true⟩
  | 127 => ⟨0, 240, 232, false⟩
  | 128 => ⟨0, 240, 359, true⟩
  | 151 => ⟨0, 352, 0, true⟩
  | 152 => ⟨0, 503, 0, false⟩
  | 163 => ⟨0, 492, 152, false⟩
  | 164 => ⟨0, 492, 315, true⟩
  | 175 => ⟨0, 0, 0, true⟩
  | 176 => ⟨0, 175, 0, false⟩
  | 239 => ⟨0, 0, 176, false⟩
  | 240 => ⟨0, 0, 415, true⟩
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
end W101Network328
