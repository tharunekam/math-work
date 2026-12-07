/-! A 122-square domino layout yields this 244-square with 30 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The coordinate data and independent cell checks are in
domino-network-six-positive-boards.json.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. -/

namespace W101Network122
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 123) (single : ∀ k : Fin 123, (row k).group = 0)
    (hb : Bounds 122 A (fun _ => 121) row)
    (hs : Separated 122 A row) (ha : (∑ k ∈ A, k * (k+1)) = 244 * 244) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 123 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 244) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 3, 4, 7, 8, 19, 20, 21, 22, 23, 24, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 47, 48, 51, 52, 121, 122}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 176, 34, true⟩
  | 2 => ⟨0, 177, 34, false⟩
  | 3 => ⟨0, 40, 40, false⟩
  | 4 => ⟨0, 40, 43, true⟩
  | 7 => ⟨0, 24, 40, true⟩
  | 8 => ⟨0, 31, 40, false⟩
  | 19 => ⟨0, 180, 34, false⟩
  | 20 => ⟨0, 180, 53, true⟩
  | 21 => ⟨0, 0, 48, true⟩
  | 22 => ⟨0, 21, 48, false⟩
  | 23 => ⟨0, 0, 0, false⟩
  | 24 => ⟨0, 0, 23, true⟩
  | 29 => ⟨0, 44, 40, true⟩
  | 30 => ⟨0, 73, 40, false⟩
  | 33 => ⟨0, 176, 0, true⟩
  | 34 => ⟨0, 209, 0, false⟩
  | 35 => ⟨0, 104, 0, true⟩
  | 36 => ⟨0, 139, 0, false⟩
  | 37 => ⟨0, 104, 36, true⟩
  | 38 => ⟨0, 141, 36, false⟩
  | 39 => ⟨0, 24, 0, true⟩
  | 40 => ⟨0, 63, 0, false⟩
  | 43 => ⟨0, 200, 34, false⟩
  | 44 => ⟨0, 200, 77, true⟩
  | 47 => ⟨0, 104, 74, true⟩
  | 48 => ⟨0, 151, 74, false⟩
  | 51 => ⟨0, 0, 70, true⟩
  | 52 => ⟨0, 51, 70, false⟩
  | 121 => ⟨0, 0, 122, true⟩
  | 122 => ⟨0, 121, 122, false⟩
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
end W101Network122
