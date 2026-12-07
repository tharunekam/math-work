namespace W101N55Anchors
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (half : ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 56) (single : ∀ k : Fin 56, (row k).group = 0)
    (hb : Bounds 55 A (fun _ => half) row)
    (hs : Separated 55 A row) (ha : (∑ k ∈ A, k * (k+1)) = (2*(half+1)) * (2*(half+1))) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 56 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 2*(half+1)) (by omega) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

namespace I40001c000d1060

def labels : Finset ℕ := {6, 7, 13, 17, 19, 20, 35, 36, 37, 55}

private def row : ℕ → Entry 0
  | 6 => ⟨0, 85, 86, false⟩
  | 7 => ⟨0, 85, 78, true⟩
  | 13 => ⟨0, 72, 78, true⟩
  | 17 => ⟨0, 55, 38, true⟩
  | 19 => ⟨0, 72, 59, false⟩
  | 20 => ⟨0, 72, 38, true⟩
  | 35 => ⟨0, 37, 56, true⟩
  | 36 => ⟨0, 0, 56, false⟩
  | 37 => ⟨0, 55, 0, true⟩
  | 55 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 45 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I40001c000d1060

namespace I3c33021100c911

def labels : Finset ℕ := {1, 5, 9, 12, 15, 16, 25, 29, 34, 41, 42, 45, 46, 51, 52, 53, 54}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 52, 52, false⟩
  | 5 => ⟨0, 103, 46, true⟩
  | 9 => ⟨0, 116, 105, true⟩
  | 12 => ⟨0, 41, 108, false⟩
  | 15 => ⟨0, 54, 105, false⟩
  | 16 => ⟨0, 108, 89, false⟩
  | 25 => ⟨0, 125, 89, true⟩
  | 29 => ⟨0, 41, 120, true⟩
  | 34 => ⟨0, 116, 115, true⟩
  | 41 => ⟨0, 0, 108, true⟩
  | 42 => ⟨0, 108, 46, true⟩
  | 45 => ⟨0, 70, 105, false⟩
  | 46 => ⟨0, 103, 0, false⟩
  | 51 => ⟨0, 52, 0, true⟩
  | 52 => ⟨0, 0, 0, true⟩
  | 53 => ⟨0, 54, 52, false⟩
  | 54 => ⟨0, 0, 53, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I3c33021100c911

namespace I3c4b021100c90b

def labels : Finset ℕ := {1, 2, 4, 9, 12, 15, 16, 25, 29, 34, 41, 42, 44, 47, 51, 52, 53, 54}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 52, 52, false⟩
  | 2 => ⟨0, 54, 105, true⟩
  | 4 => ⟨0, 103, 48, false⟩
  | 9 => ⟨0, 116, 105, true⟩
  | 12 => ⟨0, 43, 108, false⟩
  | 15 => ⟨0, 56, 105, false⟩
  | 16 => ⟨0, 108, 89, false⟩
  | 25 => ⟨0, 125, 89, true⟩
  | 29 => ⟨0, 43, 120, true⟩
  | 34 => ⟨0, 116, 115, true⟩
  | 41 => ⟨0, 108, 48, false⟩
  | 42 => ⟨0, 0, 108, false⟩
  | 44 => ⟨0, 72, 105, true⟩
  | 47 => ⟨0, 103, 0, true⟩
  | 51 => ⟨0, 52, 0, true⟩
  | 52 => ⟨0, 0, 0, true⟩
  | 53 => ⟨0, 54, 52, false⟩
  | 54 => ⟨0, 0, 53, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I3c4b021100c90b

namespace I59c88083041215

def labels : Finset ℕ := {1, 3, 5, 10, 13, 19, 25, 26, 32, 40, 44, 47, 48, 49, 52, 53, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 101, 98, true⟩
  | 3 => ⟨0, 44, 98, false⟩
  | 5 => ⟨0, 77, 66, true⟩
  | 10 => ⟨0, 44, 56, false⟩
  | 13 => ⟨0, 82, 40, false⟩
  | 19 => ⟨0, 82, 53, false⟩
  | 25 => ⟨0, 77, 72, true⟩
  | 26 => ⟨0, 55, 40, false⟩
  | 32 => ⟨0, 44, 66, false⟩
  | 40 => ⟨0, 55, 0, false⟩
  | 44 => ⟨0, 0, 56, true⟩
  | 47 => ⟨0, 102, 53, false⟩
  | 48 => ⟨0, 0, 101, true⟩
  | 49 => ⟨0, 101, 100, true⟩
  | 52 => ⟨0, 48, 98, false⟩
  | 53 => ⟨0, 96, 0, false⟩
  | 55 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I59c88083041215

namespace I20003010c04c40

def labels : Finset ℕ := {7, 11, 12, 15, 23, 24, 29, 37, 38, 54}

private def row : ℕ → Entry 0
  | 7 => ⟨0, 62, 55, true⟩
  | 11 => ⟨0, 51, 80, true⟩
  | 12 => ⟨0, 38, 80, false⟩
  | 15 => ⟨0, 54, 39, true⟩
  | 23 => ⟨0, 69, 39, true⟩
  | 24 => ⟨0, 38, 55, true⟩
  | 29 => ⟨0, 62, 63, false⟩
  | 37 => ⟨0, 0, 55, false⟩
  | 38 => ⟨0, 54, 0, true⟩
  | 54 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 45 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I20003010c04c40

namespace I20003020a04c20

def labels : Finset ℕ := {6, 11, 12, 15, 22, 24, 30, 37, 38, 54}

private def row : ℕ → Entry 0
  | 6 => ⟨0, 62, 55, false⟩
  | 11 => ⟨0, 51, 80, true⟩
  | 12 => ⟨0, 38, 80, false⟩
  | 15 => ⟨0, 54, 39, true⟩
  | 22 => ⟨0, 69, 39, false⟩
  | 24 => ⟨0, 38, 55, true⟩
  | 30 => ⟨0, 62, 61, true⟩
  | 37 => ⟨0, 0, 55, false⟩
  | 38 => ⟨0, 54, 0, true⟩
  | 54 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 45 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I20003020a04c20

namespace I59d08043041113

def labels : Finset ℕ := {1, 2, 5, 9, 13, 19, 25, 26, 31, 40, 45, 47, 48, 49, 52, 53, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 101, 98, true⟩
  | 2 => ⟨0, 46, 98, true⟩
  | 5 => ⟨0, 77, 66, true⟩
  | 9 => ⟨0, 46, 56, true⟩
  | 13 => ⟨0, 82, 40, false⟩
  | 19 => ⟨0, 82, 53, false⟩
  | 25 => ⟨0, 77, 72, true⟩
  | 26 => ⟨0, 55, 40, false⟩
  | 31 => ⟨0, 46, 66, true⟩
  | 40 => ⟨0, 55, 0, false⟩
  | 45 => ⟨0, 0, 56, false⟩
  | 47 => ⟨0, 102, 53, false⟩
  | 48 => ⟨0, 0, 101, true⟩
  | 49 => ⟨0, 101, 100, true⟩
  | 52 => ⟨0, 48, 98, false⟩
  | 53 => ⟨0, 96, 0, false⟩
  | 55 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I59d08043041113

namespace I5a91880442304e

def labels : Finset ℕ := {2, 3, 4, 7, 13, 14, 18, 23, 27, 36, 40, 41, 45, 48, 50, 52, 53, 55}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 97, 49, false⟩
  | 3 => ⟨0, 52, 49, true⟩
  | 4 => ⟨0, 68, 109, false⟩
  | 7 => ⟨0, 97, 105, true⟩
  | 13 => ⟨0, 55, 136, true⟩
  | 14 => ⟨0, 40, 136, false⟩
  | 18 => ⟨0, 55, 90, true⟩
  | 23 => ⟨0, 73, 90, false⟩
  | 27 => ⟨0, 40, 109, false⟩
  | 36 => ⟨0, 68, 113, true⟩
  | 40 => ⟨0, 0, 109, true⟩
  | 41 => ⟨0, 55, 49, false⟩
  | 45 => ⟨0, 104, 105, false⟩
  | 48 => ⟨0, 52, 0, true⟩
  | 50 => ⟨0, 100, 0, true⟩
  | 52 => ⟨0, 0, 0, true⟩
  | 53 => ⟨0, 97, 51, true⟩
  | 55 => ⟨0, 0, 53, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I5a91880442304e

namespace I71618209009902

def labels : Finset ℕ := {2, 9, 12, 13, 16, 25, 28, 34, 40, 41, 46, 47, 49, 53, 54, 55}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 46, 100, true⟩
  | 9 => ⟨0, 46, 56, true⟩
  | 12 => ⟨0, 97, 83, true⟩
  | 13 => ⟨0, 81, 41, false⟩
  | 16 => ⟨0, 81, 83, true⟩
  | 25 => ⟨0, 55, 41, false⟩
  | 28 => ⟨0, 81, 54, true⟩
  | 34 => ⟨0, 46, 66, false⟩
  | 40 => ⟨0, 55, 0, true⟩
  | 41 => ⟨0, 109, 54, true⟩
  | 46 => ⟨0, 0, 56, true⟩
  | 47 => ⟨0, 0, 103, false⟩
  | 49 => ⟨0, 48, 100, true⟩
  | 53 => ⟨0, 97, 96, true⟩
  | 54 => ⟨0, 95, 0, false⟩
  | 55 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I71618209009902

namespace I8006010a12420

def labels : Finset ℕ := {6, 11, 14, 17, 22, 24, 29, 38, 39, 52}

private def row : ℕ → Entry 0
  | 6 => ⟨0, 63, 56, false⟩
  | 11 => ⟨0, 52, 56, true⟩
  | 14 => ⟨0, 38, 53, true⟩
  | 17 => ⟨0, 52, 39, false⟩
  | 22 => ⟨0, 70, 39, true⟩
  | 24 => ⟨0, 38, 68, false⟩
  | 29 => ⟨0, 63, 62, true⟩
  | 38 => ⟨0, 0, 53, true⟩
  | 39 => ⟨0, 52, 0, false⟩
  | 52 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 45 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I8006010a12420

namespace I71918209009901

def labels : Finset ℕ := {1, 9, 12, 13, 16, 25, 28, 34, 40, 41, 45, 48, 49, 53, 54, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 46, 100, false⟩
  | 9 => ⟨0, 46, 56, true⟩
  | 12 => ⟨0, 97, 83, true⟩
  | 13 => ⟨0, 81, 41, false⟩
  | 16 => ⟨0, 81, 83, true⟩
  | 25 => ⟨0, 55, 41, false⟩
  | 28 => ⟨0, 81, 54, true⟩
  | 34 => ⟨0, 46, 66, false⟩
  | 40 => ⟨0, 55, 0, true⟩
  | 41 => ⟨0, 109, 54, true⟩
  | 45 => ⟨0, 0, 56, false⟩
  | 48 => ⟨0, 0, 101, true⟩
  | 49 => ⟨0, 48, 100, true⟩
  | 53 => ⟨0, 97, 96, true⟩
  | 54 => ⟨0, 95, 0, false⟩
  | 55 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 74 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I71918209009901

namespace I7ae00102848523

def labels : Finset ℕ := {1, 2, 6, 9, 11, 16, 19, 24, 26, 33, 46, 47, 48, 50, 52, 53, 54, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 54, 51, true⟩
  | 2 => ⟨0, 101, 51, false⟩
  | 6 => ⟨0, 67, 123, false⟩
  | 9 => ⟨0, 91, 98, false⟩
  | 11 => ⟨0, 55, 98, false⟩
  | 16 => ⟨0, 91, 107, false⟩
  | 19 => ⟨0, 48, 109, true⟩
  | 24 => ⟨0, 67, 98, true⟩
  | 26 => ⟨0, 48, 129, true⟩
  | 33 => ⟨0, 74, 123, false⟩
  | 46 => ⟨0, 55, 51, true⟩
  | 47 => ⟨0, 0, 109, false⟩
  | 48 => ⟨0, 108, 107, true⟩
  | 50 => ⟨0, 54, 0, true⟩
  | 52 => ⟨0, 104, 0, true⟩
  | 53 => ⟨0, 0, 0, false⟩
  | 54 => ⟨0, 101, 53, false⟩
  | 55 => ⟨0, 0, 53, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 77 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I7ae00102848523

namespace I101858d4

def labels : Finset ℕ := {3, 5, 7, 8, 12, 13, 15, 20, 21, 29}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 30, 35, false⟩
  | 5 => ⟨0, 30, 30, false⟩
  | 7 => ⟨0, 29, 22, true⟩
  | 8 => ⟨0, 21, 30, false⟩
  | 12 => ⟨0, 21, 38, false⟩
  | 13 => ⟨0, 36, 22, false⟩
  | 15 => ⟨0, 34, 35, false⟩
  | 20 => ⟨0, 0, 30, false⟩
  | 21 => ⟨0, 29, 0, true⟩
  | 29 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 24 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I101858d4

namespace I7ae001030444a3

def labels : Finset ℕ := {1, 2, 6, 8, 11, 15, 19, 25, 26, 33, 46, 47, 48, 50, 52, 53, 54, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 54, 51, true⟩
  | 2 => ⟨0, 101, 51, false⟩
  | 6 => ⟨0, 67, 123, false⟩
  | 8 => ⟨0, 93, 98, true⟩
  | 11 => ⟨0, 55, 98, false⟩
  | 15 => ⟨0, 93, 107, true⟩
  | 19 => ⟨0, 48, 109, true⟩
  | 25 => ⟨0, 67, 98, false⟩
  | 26 => ⟨0, 48, 129, true⟩
  | 33 => ⟨0, 74, 123, false⟩
  | 46 => ⟨0, 55, 51, true⟩
  | 47 => ⟨0, 0, 109, false⟩
  | 48 => ⟨0, 108, 107, true⟩
  | 50 => ⟨0, 54, 0, true⟩
  | 52 => ⟨0, 104, 0, true⟩
  | 53 => ⟨0, 0, 0, false⟩
  | 54 => ⟨0, 101, 53, false⟩
  | 55 => ⟨0, 0, 53, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 77 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I7ae001030444a3

namespace I4509910

def labels : Finset ℕ := {5, 9, 12, 13, 16, 21, 23, 27}

private def row : ℕ → Entry 0
  | 5 => ⟨0, 21, 28, false⟩
  | 9 => ⟨0, 27, 24, false⟩
  | 12 => ⟨0, 37, 38, false⟩
  | 13 => ⟨0, 37, 24, true⟩
  | 16 => ⟨0, 21, 33, true⟩
  | 21 => ⟨0, 0, 28, true⟩
  | 23 => ⟨0, 27, 0, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 24 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I4509910

namespace I8189958

def labels : Finset ℕ := {4, 5, 7, 9, 12, 13, 16, 20, 21, 28}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 33, 30, false⟩
  | 5 => ⟨0, 28, 30, true⟩
  | 7 => ⟨0, 20, 29, false⟩
  | 9 => ⟨0, 28, 21, false⟩
  | 12 => ⟨0, 38, 21, true⟩
  | 13 => ⟨0, 20, 36, true⟩
  | 16 => ⟨0, 33, 34, false⟩
  | 20 => ⟨0, 0, 29, true⟩
  | 21 => ⟨0, 28, 0, false⟩
  | 28 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels 24 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

#print axioms tiles
end I8189958

end W101N55Anchors
