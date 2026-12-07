/-! More 126-square witnesses in the exact registered `Tiles` predicate.
Import the official H1 packing theorem and include the worker's certificate bridge first. -/

namespace W101MoreSquares
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 52) (single : ∀ k : Fin 52, (row k).group = 0)
    (hb : Bounds 51 A (fun _ => 62) row)
    (hs : Separated 51 A row) (ha : (∑ k ∈ A, k * (k+1)) = 126 * 126) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 52 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 126) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

namespace Inventory48583030db0bf

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 13, 14, 16, 17, 19, 20, 25, 26, 33, 34, 40, 41, 43, 48, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 47, 41, true⟩
  | 2 => ⟨0, 44, 41, false⟩
  | 3 => ⟨0, 100, 93, false⟩
  | 4 => ⟨0, 100, 96, true⟩
  | 5 => ⟨0, 100, 101, false⟩
  | 6 => ⟨0, 106, 101, false⟩
  | 8 => ⟨0, 104, 93, false⟩
  | 13 => ⟨0, 113, 93, true⟩
  | 14 => ⟨0, 85, 92, false⟩
  | 16 => ⟨0, 68, 92, false⟩
  | 17 => ⟨0, 68, 108, true⟩
  | 19 => ⟨0, 106, 107, false⟩
  | 20 => ⟨0, 85, 106, false⟩
  | 25 => ⟨0, 100, 68, false⟩
  | 26 => ⟨0, 100, 41, true⟩
  | 33 => ⟨0, 35, 92, true⟩
  | 34 => ⟨0, 0, 92, false⟩
  | 40 => ⟨0, 44, 0, true⟩
  | 41 => ⟨0, 84, 0, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 43, true⟩
  | 51 => ⟨0, 48, 41, false⟩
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
end Inventory48583030db0bf

namespace Inventory485830315a87f

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 19, 21, 25, 26, 33, 34, 40, 41, 43, 48, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 47, 41, true⟩
  | 2 => ⟨0, 44, 41, false⟩
  | 3 => ⟨0, 104, 101, true⟩
  | 4 => ⟨0, 100, 101, true⟩
  | 5 => ⟨0, 107, 93, false⟩
  | 6 => ⟨0, 107, 98, true⟩
  | 7 => ⟨0, 100, 93, true⟩
  | 12 => ⟨0, 113, 93, false⟩
  | 14 => ⟨0, 85, 92, false⟩
  | 16 => ⟨0, 68, 92, false⟩
  | 17 => ⟨0, 68, 108, true⟩
  | 19 => ⟨0, 85, 106, true⟩
  | 21 => ⟨0, 104, 105, false⟩
  | 25 => ⟨0, 100, 68, false⟩
  | 26 => ⟨0, 100, 41, true⟩
  | 33 => ⟨0, 35, 92, true⟩
  | 34 => ⟨0, 0, 92, false⟩
  | 40 => ⟨0, 44, 0, true⟩
  | 41 => ⟨0, 84, 0, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 43, true⟩
  | 51 => ⟨0, 48, 41, false⟩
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
end Inventory485830315a87f

namespace Inventory4858303152edf

def labels : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 17, 19, 21, 25, 26, 33, 34, 40, 41, 43, 48, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 47, 41, true⟩
  | 2 => ⟨0, 44, 41, false⟩
  | 3 => ⟨0, 89, 104, true⟩
  | 4 => ⟨0, 106, 103, false⟩
  | 5 => ⟨0, 100, 103, false⟩
  | 7 => ⟨0, 92, 92, false⟩
  | 8 => ⟨0, 92, 99, true⟩
  | 10 => ⟨0, 100, 93, false⟩
  | 11 => ⟨0, 68, 92, true⟩
  | 12 => ⟨0, 79, 92, false⟩
  | 14 => ⟨0, 111, 93, false⟩
  | 17 => ⟨0, 89, 108, true⟩
  | 19 => ⟨0, 106, 107, false⟩
  | 21 => ⟨0, 68, 104, true⟩
  | 25 => ⟨0, 100, 68, false⟩
  | 26 => ⟨0, 100, 41, true⟩
  | 33 => ⟨0, 35, 92, true⟩
  | 34 => ⟨0, 0, 92, false⟩
  | 40 => ⟨0, 44, 0, true⟩
  | 41 => ⟨0, 84, 0, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 43, true⟩
  | 51 => ⟨0, 48, 41, false⟩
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
end Inventory4858303152edf

namespace Inventory485820327feff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 34, 40, 41, 43, 48, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 47, 41, true⟩
  | 2 => ⟨0, 44, 41, false⟩
  | 3 => ⟨0, 89, 115, false⟩
  | 4 => ⟨0, 89, 110, true⟩
  | 5 => ⟨0, 93, 112, true⟩
  | 6 => ⟨0, 100, 93, true⟩
  | 7 => ⟨0, 93, 92, true⟩
  | 8 => ⟨0, 89, 118, false⟩
  | 10 => ⟨0, 64, 92, true⟩
  | 11 => ⟨0, 52, 92, false⟩
  | 12 => ⟨0, 93, 100, false⟩
  | 13 => ⟨0, 113, 112, true⟩
  | 14 => ⟨0, 98, 112, false⟩
  | 15 => ⟨0, 74, 110, true⟩
  | 16 => ⟨0, 0, 110, false⟩
  | 17 => ⟨0, 0, 92, true⟩
  | 18 => ⟨0, 74, 92, false⟩
  | 19 => ⟨0, 106, 93, false⟩
  | 22 => ⟨0, 52, 103, true⟩
  | 25 => ⟨0, 100, 68, false⟩
  | 26 => ⟨0, 100, 41, true⟩
  | 34 => ⟨0, 17, 92, false⟩
  | 40 => ⟨0, 44, 0, true⟩
  | 41 => ⟨0, 84, 0, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 43, true⟩
  | 51 => ⟨0, 48, 41, false⟩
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
end Inventory485820327feff

end W101MoreSquares
