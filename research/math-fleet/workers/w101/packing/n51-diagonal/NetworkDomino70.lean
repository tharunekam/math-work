/-! The primitive order-ten domino square with short sides
1, 4, 8, 9, 10, 11, 15, 16, 19, 35 gives twenty oblongs tiling a 140-square.
The coordinates come from the exact horizontal-level graph census recorded in
paired-complements/receipts/global-ten-dominoes.json. -/

namespace W101Network70
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 71) (single : ∀ k : Fin 71, (row k).group = 0)
    (hb : Bounds 70 A (fun _ => 69) row)
    (hs : Separated 70 A row) (ha : (∑ k ∈ A, k * (k+1)) = 140 * 140) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 71 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 140) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 29, 30, 31, 32, 37, 38, 69, 70}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 80, 108, true⟩
  | 2 => ⟨0, 81, 108, false⟩
  | 7 => ⟨0, 76, 92, false⟩
  | 8 => ⟨0, 76, 99, true⟩
  | 15 => ⟨0, 0, 108, false⟩
  | 16 => ⟨0, 0, 123, true⟩
  | 17 => ⟨0, 84, 92, true⟩
  | 18 => ⟨0, 101, 92, false⟩
  | 19 => ⟨0, 120, 70, false⟩
  | 20 => ⟨0, 120, 89, true⟩
  | 21 => ⟨0, 76, 70, true⟩
  | 22 => ⟨0, 97, 70, false⟩
  | 29 => ⟨0, 80, 110, true⟩
  | 30 => ⟨0, 109, 110, false⟩
  | 31 => ⟨0, 16, 108, true⟩
  | 32 => ⟨0, 47, 108, false⟩
  | 37 => ⟨0, 0, 70, true⟩
  | 38 => ⟨0, 37, 70, false⟩
  | 69 => ⟨0, 0, 0, true⟩
  | 70 => ⟨0, 69, 0, false⟩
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
end W101Network70
