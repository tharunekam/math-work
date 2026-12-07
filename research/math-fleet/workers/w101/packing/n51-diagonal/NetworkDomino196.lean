/-! A 196-square domino layout yields this 392-square with 40 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The coordinate data and independent cell checks are in
domino-network-six-positive-boards.json.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. -/

namespace W101Network196
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 121) (single : ∀ k : Fin 121, (row k).group = 0)
    (hb : Bounds 120 A (fun _ => 195) row)
    (hs : Separated 120 A row) (ha : (∑ k ∈ A, k * (k+1)) = 392 * 392) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 121 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 392) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 39, 40, 43, 44, 47, 48, 51, 52, 63, 64, 69, 70, 77, 78, 87, 88, 93, 94, 99, 100, 101, 102, 119, 120}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 204, 330, true⟩
  | 2 => ⟨0, 205, 330, false⟩
  | 7 => ⟨0, 64, 120, true⟩
  | 8 => ⟨0, 71, 120, false⟩
  | 9 => ⟨0, 184, 322, true⟩
  | 10 => ⟨0, 193, 322, false⟩
  | 11 => ⟨0, 184, 332, true⟩
  | 12 => ⟨0, 195, 332, false⟩
  | 13 => ⟨0, 208, 330, true⟩
  | 14 => ⟨0, 221, 330, false⟩
  | 15 => ⟨0, 204, 314, true⟩
  | 16 => ⟨0, 219, 314, false⟩
  | 21 => ⟨0, 140, 322, true⟩
  | 22 => ⟨0, 161, 322, false⟩
  | 23 => ⟨0, 80, 120, false⟩
  | 24 => ⟨0, 80, 143, true⟩
  | 39 => ⟨0, 0, 128, true⟩
  | 40 => ⟨0, 39, 128, false⟩
  | 43 => ⟨0, 304, 176, true⟩
  | 44 => ⟨0, 347, 176, false⟩
  | 47 => ⟨0, 140, 344, true⟩
  | 48 => ⟨0, 187, 344, false⟩
  | 51 => ⟨0, 0, 168, true⟩
  | 52 => ⟨0, 51, 168, false⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 64 => ⟨0, 0, 63, true⟩
  | 69 => ⟨0, 0, 322, true⟩
  | 70 => ⟨0, 69, 322, false⟩
  | 77 => ⟨0, 236, 314, true⟩
  | 78 => ⟨0, 313, 314, false⟩
  | 87 => ⟨0, 304, 0, false⟩
  | 88 => ⟨0, 304, 87, true⟩
  | 93 => ⟨0, 204, 220, true⟩
  | 94 => ⟨0, 297, 220, false⟩
  | 99 => ⟨0, 104, 120, true⟩
  | 100 => ⟨0, 203, 120, false⟩
  | 101 => ⟨0, 0, 220, true⟩
  | 102 => ⟨0, 101, 220, false⟩
  | 119 => ⟨0, 64, 0, true⟩
  | 120 => ⟨0, 183, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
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
end W101Network196
