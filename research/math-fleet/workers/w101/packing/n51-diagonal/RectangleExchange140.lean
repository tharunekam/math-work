/-! Sixteen distinct 140-square inventories found by whole-rectangle exchanges on
W101. The original source boards include the independent reconstruction of
@yuka30240's desk note 1114138. The coordinate and exchange receipts are
N48-six-rectangular-exchange-squares.json and N48-ten-more-rectangular-exchange-squares.json.
The file uses the registered mo-314229 first child proof and OblongCertificate.Bridge. -/

namespace W101Module140
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 49) (single : ∀ k : Fin 49, (row k).group = 0)
    (hb : Bounds 48 A (fun _ => 69) row)
    (hs : Separated 48 A row) (ha : (∑ k ∈ A, k * (k+1)) = 140 * 140) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 49 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 140) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

namespace Inventory5835bcafaf47

def labels : Finset ℕ := {1, 2, 3, 7, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 30, 32, 33, 35, 37, 38, 44, 45, 47}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 13, 83, true⟩
  | 2 => ⟨0, 104, 30, false⟩
  | 3 => ⟨0, 21, 72, true⟩
  | 7 => ⟨0, 14, 68, true⟩
  | 9 => ⟨0, 14, 76, false⟩
  | 10 => ⟨0, 13, 85, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 12 => ⟨0, 0, 83, false⟩
  | 14 => ⟨0, 0, 68, true⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 20 => ⟨0, 0, 48, false⟩
  | 22 => ⟨0, 24, 72, true⟩
  | 24 => ⟨0, 21, 48, false⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 29 => ⟨0, 78, 0, true⟩
  | 30 => ⟨0, 47, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 35 => ⟨0, 104, 32, false⟩
  | 37 => ⟨0, 66, 30, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 44 => ⟨0, 46, 67, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory5835bcafaf47

namespace Inventory7035bc778f8e

def labels : Finset ℕ := {2, 3, 4, 8, 9, 10, 11, 12, 16, 17, 18, 19, 21, 22, 23, 27, 28, 29, 30, 32, 33, 35, 37, 38, 45, 46, 47}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, false⟩
  | 3 => ⟨0, 63, 76, true⟩
  | 4 => ⟨0, 58, 76, false⟩
  | 8 => ⟨0, 58, 67, true⟩
  | 9 => ⟨0, 57, 80, true⟩
  | 10 => ⟨0, 46, 80, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 12 => ⟨0, 46, 67, true⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 21 => ⟨0, 69, 90, true⟩
  | 22 => ⟨0, 46, 90, false⟩
  | 23 => ⟨0, 66, 67, false⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 29 => ⟨0, 78, 0, true⟩
  | 30 => ⟨0, 47, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 35 => ⟨0, 104, 32, false⟩
  | 37 => ⟨0, 66, 30, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 46 => ⟨0, 0, 48, true⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory7035bc778f8e

namespace Inventory7825bc27f5da

def labels : Finset ℕ := {2, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 22, 27, 28, 29, 30, 32, 33, 35, 38, 44, 45, 46, 47}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, false⟩
  | 4 => ⟨0, 100, 53, true⟩
  | 5 => ⟨0, 94, 53, false⟩
  | 7 => ⟨0, 97, 45, true⟩
  | 8 => ⟨0, 88, 45, false⟩
  | 9 => ⟨0, 94, 58, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 13 => ⟨0, 81, 53, true⟩
  | 14 => ⟨0, 66, 53, false⟩
  | 15 => ⟨0, 88, 30, false⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 22 => ⟨0, 66, 30, true⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 29 => ⟨0, 78, 0, true⟩
  | 30 => ⟨0, 47, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 35 => ⟨0, 104, 32, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 44 => ⟨0, 46, 67, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 46 => ⟨0, 0, 48, true⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory7825bc27f5da

namespace Inventory7825bc47f4fb

def labels : Finset ℕ := {1, 2, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 23, 27, 28, 29, 30, 32, 33, 35, 38, 44, 45, 46, 47}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 89, 60, true⟩
  | 2 => ⟨0, 104, 30, false⟩
  | 4 => ⟨0, 86, 62, true⟩
  | 5 => ⟨0, 80, 62, false⟩
  | 6 => ⟨0, 98, 60, true⟩
  | 7 => ⟨0, 90, 60, false⟩
  | 8 => ⟨0, 80, 54, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 13 => ⟨0, 66, 54, false⟩
  | 14 => ⟨0, 89, 46, false⟩
  | 15 => ⟨0, 89, 30, true⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 23 => ⟨0, 66, 30, true⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 29 => ⟨0, 78, 0, true⟩
  | 30 => ⟨0, 47, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 35 => ⟨0, 104, 32, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 44 => ⟨0, 46, 67, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 46 => ⟨0, 0, 48, true⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory7825bc47f4fb

namespace Inventory7831bc0fddd7

def labels : Finset ℕ := {1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 27, 28, 29, 30, 32, 33, 37, 38, 44, 45, 46, 47}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 123, 53, true⟩
  | 2 => ⟨0, 104, 30, false⟩
  | 3 => ⟨0, 123, 55, false⟩
  | 5 => ⟨0, 117, 53, false⟩
  | 7 => ⟨0, 133, 47, true⟩
  | 8 => ⟨0, 124, 47, false⟩
  | 9 => ⟨0, 117, 58, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 12 => ⟨0, 127, 55, false⟩
  | 13 => ⟨0, 104, 53, true⟩
  | 15 => ⟨0, 124, 32, false⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 20 => ⟨0, 104, 32, true⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 29 => ⟨0, 78, 0, true⟩
  | 30 => ⟨0, 47, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 37 => ⟨0, 66, 30, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 44 => ⟨0, 46, 67, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 46 => ⟨0, 0, 48, true⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory7831bc0fddd7

namespace Inventory7835ac07f57a

def labels : Finset ℕ := {2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 27, 28, 30, 32, 33, 35, 37, 38, 44, 45, 46, 47}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, false⟩
  | 4 => ⟨0, 71, 19, false⟩
  | 5 => ⟨0, 71, 13, true⟩
  | 6 => ⟨0, 70, 23, true⟩
  | 7 => ⟨0, 62, 23, false⟩
  | 9 => ⟨0, 62, 13, true⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 13 => ⟨0, 62, 0, false⟩
  | 14 => ⟨0, 47, 16, false⟩
  | 15 => ⟨0, 47, 0, true⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
  | 27 => ⟨0, 75, 112, true⟩
  | 28 => ⟨0, 46, 112, false⟩
  | 30 => ⟨0, 76, 0, false⟩
  | 32 => ⟨0, 107, 0, false⟩
  | 33 => ⟨0, 90, 67, true⟩
  | 35 => ⟨0, 104, 32, false⟩
  | 37 => ⟨0, 66, 30, false⟩
  | 38 => ⟨0, 102, 101, true⟩
  | 44 => ⟨0, 46, 67, true⟩
  | 45 => ⟨0, 0, 95, false⟩
  | 46 => ⟨0, 0, 48, true⟩
  | 47 => ⟨0, 0, 0, true⟩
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
end Inventory7835ac07f57a

namespace Inventorya82ef0d7dfba

def labels : Finset ℕ := {2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 29, 30, 31, 32, 34, 35, 36, 38, 44, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 95, 71, false⟩
  | 4 => ⟨0, 75, 49, false⟩
  | 5 => ⟨0, 92, 66, false⟩
  | 6 => ⟨0, 98, 66, true⟩
  | 8 => ⟨0, 95, 73, false⟩
  | 9 => ⟨0, 86, 71, true⟩
  | 10 => ⟨0, 75, 71, false⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 12 => ⟨0, 92, 53, true⟩
  | 13 => ⟨0, 44, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 17 => ⟨0, 75, 53, true⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 23 => ⟨0, 80, 30, false⟩
  | 24 => ⟨0, 58, 81, true⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 44, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 44 => ⟨0, 0, 49, true⟩
  | 46 => ⟨0, 0, 94, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventorya82ef0d7dfba

namespace Inventorya82ef856f7ef

def labels : Finset ℕ := {1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 23, 28, 29, 30, 31, 32, 34, 35, 36, 38, 44, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 71, 98, false⟩
  | 2 => ⟨0, 71, 95, true⟩
  | 3 => ⟨0, 68, 95, true⟩
  | 4 => ⟨0, 75, 49, false⟩
  | 6 => ⟨0, 76, 99, true⟩
  | 7 => ⟨0, 68, 99, false⟩
  | 8 => ⟨0, 73, 91, false⟩
  | 9 => ⟨0, 73, 81, true⟩
  | 10 => ⟨0, 58, 95, true⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 13 => ⟨0, 44, 81, false⟩
  | 14 => ⟨0, 58, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 23 => ⟨0, 80, 30, false⟩
  | 28 => ⟨0, 75, 53, false⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 44, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 44 => ⟨0, 0, 49, true⟩
  | 46 => ⟨0, 0, 94, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventorya82ef856f7ef

namespace Inventorya82ef8c6df5f

def labels : Finset ℕ := {1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 23, 24, 28, 29, 30, 31, 32, 34, 35, 36, 38, 44, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 94, 92, true⟩
  | 2 => ⟨0, 93, 99, true⟩
  | 3 => ⟨0, 89, 99, false⟩
  | 4 => ⟨0, 75, 49, false⟩
  | 5 => ⟨0, 89, 94, false⟩
  | 7 => ⟨0, 82, 94, true⟩
  | 9 => ⟨0, 95, 92, true⟩
  | 10 => ⟨0, 94, 81, true⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 12 => ⟨0, 82, 81, true⟩
  | 13 => ⟨0, 44, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 23 => ⟨0, 80, 30, false⟩
  | 24 => ⟨0, 58, 81, true⟩
  | 28 => ⟨0, 75, 53, false⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 44, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 44 => ⟨0, 0, 49, true⟩
  | 46 => ⟨0, 0, 94, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventorya82ef8c6df5f

namespace Inventorya82ef8d6d407

def labels : Finset ℕ := {1, 2, 3, 11, 13, 15, 16, 18, 19, 21, 23, 24, 28, 29, 30, 31, 32, 34, 35, 36, 38, 44, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 78, 52, false⟩
  | 2 => ⟨0, 78, 49, true⟩
  | 3 => ⟨0, 75, 49, true⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 13 => ⟨0, 44, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 23 => ⟨0, 80, 30, false⟩
  | 24 => ⟨0, 58, 81, true⟩
  | 28 => ⟨0, 75, 53, false⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 44, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 44 => ⟨0, 0, 49, true⟩
  | 46 => ⟨0, 0, 94, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventorya82ef8d6d407

namespace Inventoryb84da8a3ee36

def labels : Finset ℕ := {2, 3, 5, 6, 10, 11, 12, 14, 15, 16, 17, 18, 22, 24, 28, 30, 32, 33, 35, 36, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 30, 104, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 5 => ⟨0, 24, 56, false⟩
  | 6 => ⟨0, 24, 49, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 11 => ⟨0, 13, 49, true⟩
  | 12 => ⟨0, 0, 49, false⟩
  | 14 => ⟨0, 0, 92, true⟩
  | 15 => ⟨0, 14, 92, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 18 => ⟨0, 30, 49, true⟩
  | 22 => ⟨0, 48, 46, false⟩
  | 24 => ⟨0, 71, 46, true⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 30 => ⟨0, 0, 61, true⟩
  | 32 => ⟨0, 0, 107, true⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 35 => ⟨0, 32, 104, true⟩
  | 36 => ⟨0, 30, 68, false⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 46 => ⟨0, 48, 0, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryb84da8a3ee36

namespace Inventoryb853a895ee37

def labels : Finset ℕ := {1, 2, 3, 5, 6, 10, 11, 12, 14, 15, 16, 17, 19, 21, 24, 28, 30, 32, 33, 34, 37, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 30, 106, false⟩
  | 2 => ⟨0, 48, 46, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 5 => ⟨0, 24, 56, false⟩
  | 6 => ⟨0, 24, 49, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 11 => ⟨0, 13, 49, true⟩
  | 12 => ⟨0, 0, 49, false⟩
  | 14 => ⟨0, 0, 92, true⟩
  | 15 => ⟨0, 14, 92, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 21 => ⟨0, 50, 46, true⟩
  | 24 => ⟨0, 71, 46, true⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 30 => ⟨0, 0, 61, true⟩
  | 32 => ⟨0, 0, 107, true⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 46 => ⟨0, 48, 0, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryb853a895ee37

namespace Inventoryb853a8a3ee35

def labels : Finset ℕ := {1, 3, 5, 6, 10, 11, 12, 14, 15, 16, 17, 18, 22, 24, 28, 30, 32, 33, 34, 37, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 30, 106, false⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 5 => ⟨0, 24, 56, false⟩
  | 6 => ⟨0, 24, 49, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 11 => ⟨0, 13, 49, true⟩
  | 12 => ⟨0, 0, 49, false⟩
  | 14 => ⟨0, 0, 92, true⟩
  | 15 => ⟨0, 14, 92, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 18 => ⟨0, 30, 49, true⟩
  | 22 => ⟨0, 48, 46, false⟩
  | 24 => ⟨0, 71, 46, true⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 30 => ⟨0, 0, 61, true⟩
  | 32 => ⟨0, 0, 107, true⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 46 => ⟨0, 48, 0, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryb853a8a3ee35

namespace Inventoryb853a913ee33

def labels : Finset ℕ := {1, 2, 5, 6, 10, 11, 12, 14, 15, 16, 17, 18, 21, 25, 28, 30, 32, 33, 34, 37, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 30, 106, false⟩
  | 2 => ⟨0, 67, 68, true⟩
  | 5 => ⟨0, 24, 56, false⟩
  | 6 => ⟨0, 24, 49, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 11 => ⟨0, 13, 49, true⟩
  | 12 => ⟨0, 0, 49, false⟩
  | 14 => ⟨0, 0, 92, true⟩
  | 15 => ⟨0, 14, 92, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 18 => ⟨0, 30, 49, true⟩
  | 21 => ⟨0, 48, 46, true⟩
  | 25 => ⟨0, 69, 46, false⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 30 => ⟨0, 0, 61, true⟩
  | 32 => ⟨0, 0, 107, true⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 46 => ⟨0, 48, 0, false⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryb853a913ee33

namespace Inventoryd82b7819a7ef

def labels : Finset ℕ := {1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 16, 17, 20, 21, 28, 29, 30, 31, 33, 34, 36, 38, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 106, true⟩
  | 3 => ⟨0, 67, 70, false⟩
  | 4 => ⟨0, 81, 62, false⟩
  | 6 => ⟨0, 89, 66, true⟩
  | 7 => ⟨0, 81, 66, false⟩
  | 8 => ⟨0, 86, 58, false⟩
  | 9 => ⟨0, 86, 48, true⟩
  | 10 => ⟨0, 71, 62, true⟩
  | 11 => ⟨0, 95, 90, true⟩
  | 14 => ⟨0, 71, 48, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 20 => ⟨0, 30, 49, true⟩
  | 21 => ⟨0, 50, 48, true⟩
  | 28 => ⟨0, 67, 73, true⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 36 => ⟨0, 30, 70, false⟩
  | 38 => ⟨0, 67, 102, false⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 47 => ⟨0, 48, 0, true⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryd82b7819a7ef

namespace Inventoryd84da84dee37

def labels : Finset ℕ := {1, 2, 3, 5, 6, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 28, 30, 32, 33, 35, 36, 39, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 104, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 5 => ⟨0, 24, 56, false⟩
  | 6 => ⟨0, 24, 49, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 11 => ⟨0, 13, 49, true⟩
  | 12 => ⟨0, 0, 49, false⟩
  | 14 => ⟨0, 0, 92, true⟩
  | 15 => ⟨0, 14, 92, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 20 => ⟨0, 50, 48, false⟩
  | 23 => ⟨0, 71, 48, false⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 30 => ⟨0, 0, 61, true⟩
  | 32 => ⟨0, 0, 107, true⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 35 => ⟨0, 32, 104, true⟩
  | 36 => ⟨0, 30, 68, false⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 47 => ⟨0, 48, 0, true⟩
  | 48 => ⟨0, 0, 0, true⟩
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
end Inventoryd84da84dee37

end W101Module140
