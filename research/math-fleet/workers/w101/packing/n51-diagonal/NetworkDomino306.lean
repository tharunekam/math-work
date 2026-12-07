/-! A 306-square domino layout yields this 612-square with 32 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The coordinate data and independent cell checks are in
domino-network-six-positive-boards.json.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. -/

namespace W101Network306
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 223) (single : ∀ k : Fin 223, (row k).group = 0)
    (hb : Bounds 222 A (fun _ => 305) row)
    (hs : Separated 222 A row) (ha : (∑ k ∈ A, k * (k+1)) = 612 * 612) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 223 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 612) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {7, 8, 11, 12, 37, 38, 39, 40, 43, 44, 45, 46, 53, 54, 55, 56, 61, 62, 63, 64, 67, 68, 87, 88, 167, 168, 189, 190, 199, 200, 221, 222}

private def row : ℕ → Entry 0
  | 7 => ⟨0, 54, 504, false⟩
  | 8 => ⟨0, 54, 511, true⟩
  | 11 => ⟨0, 476, 444, true⟩
  | 12 => ⟨0, 487, 444, false⟩
  | 37 => ⟨0, 62, 444, false⟩
  | 38 => ⟨0, 62, 481, true⟩
  | 39 => ⟨0, 436, 444, false⟩
  | 40 => ⟨0, 436, 483, true⟩
  | 43 => ⟨0, 412, 400, true⟩
  | 44 => ⟨0, 455, 400, false⟩
  | 45 => ⟨0, 54, 520, false⟩
  | 46 => ⟨0, 54, 565, true⟩
  | 53 => ⟨0, 0, 504, false⟩
  | 54 => ⟨0, 0, 557, true⟩
  | 55 => ⟨0, 500, 400, true⟩
  | 56 => ⟨0, 555, 400, false⟩
  | 61 => ⟨0, 0, 380, false⟩
  | 62 => ⟨0, 0, 441, true⟩
  | 63 => ⟨0, 62, 380, true⟩
  | 64 => ⟨0, 125, 380, false⟩
  | 67 => ⟨0, 476, 456, true⟩
  | 68 => ⟨0, 543, 456, false⟩
  | 87 => ⟨0, 436, 524, true⟩
  | 88 => ⟨0, 523, 524, false⟩
  | 167 => ⟨0, 100, 444, true⟩
  | 168 => ⟨0, 267, 444, false⟩
  | 189 => ⟨0, 0, 0, false⟩
  | 190 => ⟨0, 0, 189, true⟩
  | 199 => ⟨0, 412, 0, false⟩
  | 200 => ⟨0, 412, 199, true⟩
  | 221 => ⟨0, 190, 0, false⟩
  | 222 => ⟨0, 190, 221, true⟩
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
end W101Network306
