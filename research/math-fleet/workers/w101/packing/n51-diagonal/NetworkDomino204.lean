/-! A 204-square domino layout yields this 408-square with 24 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The coordinate data and independent cell checks are in
domino-network-six-positive-boards.json.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. -/

namespace W101Network204
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 165) (single : ∀ k : Fin 165, (row k).group = 0)
    (hb : Bounds 164 A (fun _ => 203) row)
    (hs : Separated 164 A row) (ha : (∑ k ∈ A, k * (k+1)) = 408 * 408) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 165 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 408) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {3, 4, 5, 6, 31, 32, 37, 38, 51, 52, 71, 72, 77, 78, 79, 80, 87, 88, 103, 104, 121, 122, 163, 164}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 160, 328, false⟩
  | 4 => ⟨0, 160, 331, true⟩
  | 5 => ⟨0, 240, 298, true⟩
  | 6 => ⟨0, 245, 298, false⟩
  | 31 => ⟨0, 240, 304, true⟩
  | 32 => ⟨0, 271, 304, false⟩
  | 37 => ⟨0, 164, 298, true⟩
  | 38 => ⟨0, 201, 298, false⟩
  | 51 => ⟨0, 252, 200, false⟩
  | 52 => ⟨0, 252, 251, true⟩
  | 71 => ⟨0, 160, 336, true⟩
  | 72 => ⟨0, 231, 336, false⟩
  | 77 => ⟨0, 252, 122, true⟩
  | 78 => ⟨0, 329, 122, false⟩
  | 79 => ⟨0, 0, 328, true⟩
  | 80 => ⟨0, 79, 328, false⟩
  | 87 => ⟨0, 164, 122, false⟩
  | 88 => ⟨0, 164, 209, true⟩
  | 103 => ⟨0, 304, 200, false⟩
  | 104 => ⟨0, 304, 303, true⟩
  | 121 => ⟨0, 164, 0, true⟩
  | 122 => ⟨0, 285, 0, false⟩
  | 163 => ⟨0, 0, 0, false⟩
  | 164 => ⟨0, 0, 163, true⟩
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
end W101Network204
