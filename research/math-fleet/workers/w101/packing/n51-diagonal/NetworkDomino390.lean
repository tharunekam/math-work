/-! A 390-square domino layout yields this 780-square with 32 distinct
consecutive-sided oblongs by doubling and splitting each domino.
The source graph is retained in domino-network-stretched-inputs.json, index 110.
This module uses the registered mo-314229 first child proof and
OblongCertificate.Bridge. -/

namespace W101Network390
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 223) (single : ∀ k : Fin 223, (row k).group = 0)
    (hb : Bounds 222 A (fun _ => 389) row)
    (hs : Separated 222 A row) (ha : (∑ k ∈ A, k * (k+1)) = 780 * 780) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 223 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 780) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {9, 10, 39, 40, 47, 48, 59, 60, 79, 80, 87, 88, 99, 100, 109, 110, 127, 128, 129, 130, 159, 160, 171, 172, 175, 176, 209, 210, 217, 218, 221, 222}

private def row : ℕ → Entry 0
  | 9 => ⟨0, 660, 620, false⟩
  | 10 => ⟨0, 660, 629, true⟩
  | 39 => ⟨0, 620, 620, false⟩
  | 40 => ⟨0, 620, 659, true⟩
  | 47 => ⟨0, 300, 524, false⟩
  | 48 => ⟨0, 300, 571, true⟩
  | 59 => ⟨0, 660, 640, true⟩
  | 60 => ⟨0, 719, 640, false⟩
  | 79 => ⟨0, 620, 700, true⟩
  | 80 => ⟨0, 699, 700, false⟩
  | 87 => ⟨0, 172, 436, true⟩
  | 88 => ⟨0, 259, 436, false⟩
  | 99 => ⟨0, 570, 420, false⟩
  | 100 => ⟨0, 570, 519, true⟩
  | 109 => ⟨0, 670, 420, false⟩
  | 110 => ⟨0, 670, 529, true⟩
  | 127 => ⟨0, 172, 524, false⟩
  | 128 => ⟨0, 172, 651, true⟩
  | 129 => ⟨0, 218, 176, false⟩
  | 130 => ⟨0, 218, 305, true⟩
  | 159 => ⟨0, 300, 620, true⟩
  | 160 => ⟨0, 459, 620, false⟩
  | 171 => ⟨0, 0, 436, false⟩
  | 172 => ⟨0, 0, 607, true⟩
  | 175 => ⟨0, 218, 0, true⟩
  | 176 => ⟨0, 393, 0, false⟩
  | 209 => ⟨0, 570, 0, false⟩
  | 210 => ⟨0, 570, 209, true⟩
  | 217 => ⟨0, 0, 0, false⟩
  | 218 => ⟨0, 0, 217, true⟩
  | 221 => ⟨0, 348, 176, false⟩
  | 222 => ⟨0, 348, 397, true⟩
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
end W101Network390
