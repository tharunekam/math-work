/-! An 88-square domino layout yields this 176-square with 30 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The source graph is retained in domino-network-stretched-inputs.json, index 94.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. Kernel verification is pending. -/

namespace W101Network88
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 65) (single : ∀ k : Fin 65, (row k).group = 0)
    (hb : Bounds 64 A (fun _ => 87) row)
    (hs : Separated 64 A row) (ha : (∑ k ∈ A, k * (k+1)) = 176 * 176) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 65 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 176) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 31, 32, 33, 34, 37, 38, 41, 42, 45, 46, 47, 48, 63, 64}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 130, 76, false⟩
  | 4 => ⟨0, 130, 79, true⟩
  | 7 => ⟨0, 96, 76, true⟩
  | 8 => ⟨0, 103, 76, false⟩
  | 9 => ⟨0, 86, 64, false⟩
  | 10 => ⟨0, 86, 73, true⟩
  | 11 => ⟨0, 86, 84, false⟩
  | 12 => ⟨0, 86, 95, true⟩
  | 13 => ⟨0, 98, 84, false⟩
  | 14 => ⟨0, 98, 97, true⟩
  | 15 => ⟨0, 64, 48, true⟩
  | 16 => ⟨0, 79, 48, false⟩
  | 17 => ⟨0, 112, 76, false⟩
  | 18 => ⟨0, 112, 93, true⟩
  | 21 => ⟨0, 64, 64, false⟩
  | 22 => ⟨0, 64, 85, true⟩
  | 31 => ⟨0, 98, 112, false⟩
  | 32 => ⟨0, 98, 143, true⟩
  | 33 => ⟨0, 64, 108, false⟩
  | 34 => ⟨0, 64, 141, true⟩
  | 37 => ⟨0, 96, 0, false⟩
  | 38 => ⟨0, 96, 37, true⟩
  | 41 => ⟨0, 134, 0, false⟩
  | 42 => ⟨0, 134, 41, true⟩
  | 45 => ⟨0, 130, 84, false⟩
  | 46 => ⟨0, 130, 129, true⟩
  | 47 => ⟨0, 0, 0, true⟩
  | 48 => ⟨0, 47, 0, false⟩
  | 63 => ⟨0, 0, 48, false⟩
  | 64 => ⟨0, 0, 111, true⟩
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
end W101Network88
