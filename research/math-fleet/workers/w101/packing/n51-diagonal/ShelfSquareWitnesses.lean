/-! Concrete inputs to the two-square shelf theorem and the four-oblong frames.
Include the registered H1 packing theorem, OblongCertificate.Bridge and
W101Shelf.TwoSquareShelf before this file. -/
namespace W101ShelfWitnesses
open OMA.S_mo_314229 OblongCertificate W101Shelf

private theorem packRows (A : Finset ℕ) (n half : ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range (n+1)) (single : ∀ k : Fin (n+1), (row k).group = 0)
    (hb : Bounds n A (fun _ => half) row) (hs : Separated n A row)
    (ha : (∑ k ∈ A, k * (k+1)) = (2*(half+1))*(2*(half+1))) :
    Packing A (2*(half+1)) (2*(half+1)) := by
  have small {k : ℕ} (hk : k ∈ A) : k < n+1 := Finset.mem_range.mp (subset hk)
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_, ha⟩
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)

namespace I202a0e92
def labels : Finset ℕ := {2, 5, 8, 10, 11, 12, 18, 20, 22, 30}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 18, 22, false⟩
  | 5 => ⟨0, 12, 19, false⟩
  | 8 => ⟨0, 12, 24, false⟩
  | 10 => ⟨0, 18, 12, false⟩
  | 11 => ⟨0, 18, 0, true⟩
  | 12 => ⟨0, 0, 19, true⟩
  | 18 => ⟨0, 0, 0, true⟩
  | 20 => ⟨0, 0, 32, false⟩
  | 22 => ⟨0, 29, 0, false⟩
  | 30 => ⟨0, 21, 22, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 52 52 := by
  apply packRows labels 30 25 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I202a0e92

namespace I1051310c
def labels : Finset ℕ := {3, 4, 9, 13, 14, 17, 21, 23, 29}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 28, 18, true⟩
  | 4 => ⟨0, 23, 18, false⟩
  | 9 => ⟨0, 14, 18, true⟩
  | 13 => ⟨0, 0, 15, false⟩
  | 14 => ⟨0, 0, 0, true⟩
  | 17 => ⟨0, 14, 0, true⟩
  | 21 => ⟨0, 31, 0, true⟩
  | 23 => ⟨0, 0, 28, true⟩
  | 29 => ⟨0, 23, 22, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 52 52 := by
  apply packRows labels 29 25 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I1051310c

namespace I802a058a4
def labels : Finset ℕ := {3, 6, 8, 12, 13, 15, 22, 24, 26, 36}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 22, 26, true⟩
  | 6 => ⟨0, 16, 23, true⟩
  | 8 => ⟨0, 16, 30, false⟩
  | 12 => ⟨0, 22, 14, false⟩
  | 13 => ⟨0, 22, 0, true⟩
  | 15 => ⟨0, 0, 23, false⟩
  | 22 => ⟨0, 0, 0, true⟩
  | 24 => ⟨0, 0, 38, false⟩
  | 26 => ⟨0, 35, 0, false⟩
  | 36 => ⟨0, 25, 26, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 62 62 := by
  apply packRows labels 36 30 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I802a058a4

namespace I40503831b
def labels : Finset ℕ := {1, 2, 4, 5, 9, 10, 16, 17, 18, 25, 27, 35}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 18, 17, true⟩
  | 2 => ⟨0, 17, 19, true⟩
  | 4 => ⟨0, 19, 17, true⟩
  | 5 => ⟨0, 17, 22, false⟩
  | 9 => ⟨0, 17, 27, true⟩
  | 10 => ⟨0, 23, 17, false⟩
  | 16 => ⟨0, 18, 0, true⟩
  | 17 => ⟨0, 0, 19, true⟩
  | 18 => ⟨0, 0, 0, true⟩
  | 25 => ⟨0, 0, 37, false⟩
  | 27 => ⟨0, 34, 0, false⟩
  | 35 => ⟨0, 26, 27, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 62 62 := by
  apply packRows labels 35 30 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I40503831b

namespace I802a05912
def labels : Finset ℕ := {2, 5, 9, 12, 13, 15, 22, 24, 26, 36}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 22, 26, false⟩
  | 5 => ⟨0, 16, 23, false⟩
  | 9 => ⟨0, 16, 28, true⟩
  | 12 => ⟨0, 22, 14, false⟩
  | 13 => ⟨0, 22, 0, true⟩
  | 15 => ⟨0, 0, 23, false⟩
  | 22 => ⟨0, 0, 0, true⟩
  | 24 => ⟨0, 0, 38, false⟩
  | 26 => ⟨0, 35, 0, false⟩
  | 36 => ⟨0, 25, 26, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 62 62 := by
  apply packRows labels 36 30 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I802a05912

namespace Ia802a44d
def labels : Finset ℕ := {1, 3, 4, 7, 11, 14, 16, 18, 28, 30, 32}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 15, 17, true⟩
  | 3 => ⟨0, 30, 26, false⟩
  | 4 => ⟨0, 26, 26, true⟩
  | 7 => ⟨0, 26, 19, false⟩
  | 11 => ⟨0, 15, 19, true⟩
  | 14 => ⟨0, 0, 17, false⟩
  | 16 => ⟨0, 0, 0, true⟩
  | 18 => ⟨0, 16, 0, true⟩
  | 28 => ⟨0, 34, 0, true⟩
  | 30 => ⟨0, 0, 31, true⟩
  | 32 => ⟨0, 30, 29, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 62 62 := by
  apply packRows labels 32 30 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Ia802a44d

namespace I8031058a2
def labels : Finset ℕ := {2, 6, 8, 12, 13, 15, 21, 25, 26, 36}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 26, 22, true⟩
  | 6 => ⟨0, 21, 16, false⟩
  | 8 => ⟨0, 28, 16, true⟩
  | 12 => ⟨0, 14, 22, true⟩
  | 13 => ⟨0, 0, 22, false⟩
  | 15 => ⟨0, 21, 0, true⟩
  | 21 => ⟨0, 0, 0, true⟩
  | 25 => ⟨0, 36, 0, false⟩
  | 26 => ⟨0, 0, 35, true⟩
  | 36 => ⟨0, 26, 25, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 62 62 := by
  apply packRows labels 36 30 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I8031058a2

namespace I200680b142
def labels : Finset ℕ := {2, 7, 9, 13, 14, 16, 24, 26, 27, 38}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 28, 25, false⟩
  | 7 => ⟨0, 24, 17, true⟩
  | 9 => ⟨0, 31, 17, true⟩
  | 13 => ⟨0, 15, 25, true⟩
  | 14 => ⟨0, 0, 25, false⟩
  | 16 => ⟨0, 24, 0, true⟩
  | 24 => ⟨0, 0, 0, true⟩
  | 26 => ⟨0, 40, 0, true⟩
  | 27 => ⟨0, 0, 39, false⟩
  | 38 => ⟨0, 28, 27, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 66 66 := by
  apply packRows labels 38 32 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I200680b142

namespace I818114688
def labels : Finset ℕ := {4, 8, 10, 11, 15, 17, 21, 28, 29, 36}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 11, 16, true⟩
  | 8 => ⟨0, 29, 21, true⟩
  | 10 => ⟨0, 0, 28, false⟩
  | 11 => ⟨0, 0, 16, true⟩
  | 15 => ⟨0, 0, 0, true⟩
  | 17 => ⟨0, 11, 21, false⟩
  | 21 => ⟨0, 15, 0, false⟩
  | 28 => ⟨0, 0, 38, false⟩
  | 29 => ⟨0, 37, 0, true⟩
  | 36 => ⟨0, 29, 30, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 66 66 := by
  apply packRows labels 36 32 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I818114688

namespace I830034639
def labels : Finset ℕ := {1, 4, 5, 6, 10, 11, 15, 17, 18, 29, 30, 36}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 18, 17, true⟩
  | 4 => ⟨0, 15, 19, true⟩
  | 5 => ⟨0, 25, 29, true⟩
  | 6 => ⟨0, 19, 17, true⟩
  | 10 => ⟨0, 15, 24, true⟩
  | 11 => ⟨0, 25, 17, true⟩
  | 15 => ⟨0, 0, 19, true⟩
  | 17 => ⟨0, 18, 0, false⟩
  | 18 => ⟨0, 0, 0, true⟩
  | 29 => ⟨0, 36, 0, false⟩
  | 30 => ⟨0, 0, 35, true⟩
  | 36 => ⟨0, 30, 29, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 66 66 := by
  apply packRows labels 36 32 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I830034639

namespace I202820d164
def labels : Finset ℕ := {3, 6, 7, 9, 13, 15, 16, 22, 28, 30, 38}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 9, 23, false⟩
  | 6 => ⟨0, 9, 16, true⟩
  | 7 => ⟨0, 29, 23, false⟩
  | 9 => ⟨0, 0, 16, true⟩
  | 13 => ⟨0, 0, 26, true⟩
  | 15 => ⟨0, 0, 0, true⟩
  | 16 => ⟨0, 13, 23, true⟩
  | 22 => ⟨0, 15, 0, true⟩
  | 28 => ⟨0, 0, 40, false⟩
  | 30 => ⟨0, 37, 0, false⟩
  | 38 => ⟨0, 29, 30, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 68 68 := by
  apply packRows labels 38 33 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I202820d164

namespace I10500b2082
def labels : Finset ℕ := {2, 8, 14, 17, 18, 20, 29, 31, 37}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 18, 17, false⟩
  | 8 => ⟨0, 21, 31, false⟩
  | 14 => ⟨0, 21, 17, false⟩
  | 17 => ⟨0, 18, 0, false⟩
  | 18 => ⟨0, 0, 0, true⟩
  | 20 => ⟨0, 0, 19, false⟩
  | 29 => ⟨0, 0, 39, false⟩
  | 31 => ⟨0, 36, 0, false⟩
  | 37 => ⟨0, 30, 31, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 68 68 := by
  apply packRows labels 37 33 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I10500b2082

namespace I800a813242
def labels : Finset ℕ := {2, 7, 10, 13, 14, 17, 24, 26, 28, 40}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 28, 25, false⟩
  | 7 => ⟨0, 24, 17, true⟩
  | 10 => ⟨0, 31, 17, false⟩
  | 13 => ⟨0, 15, 25, true⟩
  | 14 => ⟨0, 0, 25, false⟩
  | 17 => ⟨0, 24, 0, false⟩
  | 24 => ⟨0, 0, 0, true⟩
  | 26 => ⟨0, 42, 0, true⟩
  | 28 => ⟨0, 0, 39, true⟩
  | 40 => ⟨0, 28, 27, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 68 68 := by
  apply packRows labels 40 33 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I800a813242

namespace I203010c998
def labels : Finset ℕ := {4, 5, 8, 9, 12, 15, 16, 21, 29, 30, 38}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 9, 21, true⟩
  | 5 => ⟨0, 9, 16, false⟩
  | 8 => ⟨0, 29, 21, true⟩
  | 9 => ⟨0, 0, 16, true⟩
  | 12 => ⟨0, 0, 26, false⟩
  | 15 => ⟨0, 0, 0, true⟩
  | 16 => ⟨0, 13, 21, true⟩
  | 21 => ⟨0, 15, 0, false⟩
  | 29 => ⟨0, 0, 38, true⟩
  | 30 => ⟨0, 37, 0, false⟩
  | 38 => ⟨0, 29, 30, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 68 68 := by
  apply packRows labels 38 33 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end I203010c998

namespace I6000846fff7
def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 28, 42, 43}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 31, 28, false⟩
  | 2 => ⟨0, 29, 68, false⟩
  | 3 => ⟨0, 29, 64, true⟩
  | 5 => ⟨0, 18, 23, false⟩
  | 6 => ⟨0, 37, 57, true⟩
  | 7 => ⟨0, 29, 57, false⟩
  | 8 => ⟨0, 24, 20, false⟩
  | 9 => ⟨0, 33, 20, false⟩
  | 10 => ⟨0, 32, 76, false⟩
  | 11 => ⟨0, 32, 64, true⟩
  | 12 => ⟨0, 31, 29, true⟩
  | 13 => ⟨0, 18, 28, true⟩
  | 14 => ⟨0, 29, 42, true⟩
  | 15 => ⟨0, 17, 70, true⟩
  | 16 => ⟨0, 0, 70, false⟩
  | 18 => ⟨0, 0, 23, true⟩
  | 19 => ⟨0, 24, 0, true⟩
  | 23 => ⟨0, 0, 0, false⟩
  | 28 => ⟨0, 0, 42, false⟩
  | 42 => ⟨0, 43, 0, false⟩
  | 43 => ⟨0, 43, 42, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 86 86 := by
  apply packRows labels 43 42 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 86) (by decide) labels packing.x packing.y packing.r
    packing.bounds packing.sep packing.area
#print axioms tiles
end I6000846fff7

namespace Ic00044edfff
def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 23, 27, 43, 44}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 24, 21, true⟩
  | 2 => ⟨0, 30, 85, true⟩
  | 3 => ⟨0, 26, 85, false⟩
  | 4 => ⟨0, 28, 75, true⟩
  | 5 => ⟨0, 26, 80, false⟩
  | 6 => ⟨0, 19, 23, true⟩
  | 7 => ⟨0, 19, 80, true⟩
  | 8 => ⟨0, 25, 21, true⟩
  | 9 => ⟨0, 19, 70, true⟩
  | 10 => ⟨0, 33, 33, false⟩
  | 11 => ⟨0, 33, 21, true⟩
  | 12 => ⟨0, 32, 75, true⟩
  | 13 => ⟨0, 19, 30, false⟩
  | 15 => ⟨0, 28, 60, false⟩
  | 16 => ⟨0, 28, 43, true⟩
  | 18 => ⟨0, 0, 70, false⟩
  | 19 => ⟨0, 0, 23, true⟩
  | 20 => ⟨0, 24, 0, true⟩
  | 23 => ⟨0, 0, 0, false⟩
  | 27 => ⟨0, 0, 43, false⟩
  | 43 => ⟨0, 44, 0, false⟩
  | 44 => ⟨0, 44, 43, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 88 88 := by
  apply packRows labels 44 43 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 88) (by decide) labels packing.x packing.y packing.r
    packing.bounds packing.sep packing.area
#print axioms tiles
end Ic00044edfff

namespace Ic000439dfff
def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 27, 43, 44}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 33, 34, true⟩
  | 2 => ⟨0, 30, 85, true⟩
  | 3 => ⟨0, 26, 85, false⟩
  | 4 => ⟨0, 28, 75, true⟩
  | 5 => ⟨0, 26, 80, false⟩
  | 6 => ⟨0, 28, 36, true⟩
  | 7 => ⟨0, 20, 36, false⟩
  | 8 => ⟨0, 17, 80, false⟩
  | 9 => ⟨0, 34, 34, false⟩
  | 10 => ⟨0, 17, 70, false⟩
  | 11 => ⟨0, 33, 22, true⟩
  | 12 => ⟨0, 32, 75, true⟩
  | 13 => ⟨0, 20, 22, true⟩
  | 15 => ⟨0, 28, 60, false⟩
  | 16 => ⟨0, 28, 43, true⟩
  | 17 => ⟨0, 0, 70, true⟩
  | 20 => ⟨0, 0, 22, true⟩
  | 21 => ⟨0, 23, 0, true⟩
  | 22 => ⟨0, 0, 0, false⟩
  | 27 => ⟨0, 0, 43, false⟩
  | 43 => ⟨0, 44, 0, false⟩
  | 44 => ⟨0, 44, 43, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 88 88 := by
  apply packRows labels 44 43 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 88) (by decide) labels packing.x packing.y packing.r
    packing.bounds packing.sep packing.area
#print axioms tiles
end Ic000439dfff

namespace I60000000002148a026e29c75
def labels : Finset ℕ := {1, 3, 5, 6, 7, 11, 12, 13, 16, 18, 22, 23, 24, 26, 27, 30, 38, 40, 44, 47, 49, 54, 94, 95}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 52, 38, false⟩
  | 3 => ⟨0, 24, 165, false⟩
  | 5 => ⟨0, 39, 138, false⟩
  | 6 => ⟨0, 65, 31, true⟩
  | 7 => ⟨0, 39, 143, false⟩
  | 11 => ⟨0, 28, 138, true⟩
  | 12 => ⟨0, 52, 26, false⟩
  | 13 => ⟨0, 38, 26, false⟩
  | 16 => ⟨0, 54, 38, false⟩
  | 18 => ⟨0, 28, 150, false⟩
  | 22 => ⟨0, 24, 168, false⟩
  | 23 => ⟨0, 71, 31, false⟩
  | 24 => ⟨0, 0, 165, true⟩
  | 26 => ⟨0, 38, 0, false⟩
  | 27 => ⟨0, 0, 138, false⟩
  | 30 => ⟨0, 65, 0, true⟩
  | 38 => ⟨0, 0, 0, true⟩
  | 40 => ⟨0, 54, 54, false⟩
  | 44 => ⟨0, 0, 94, false⟩
  | 47 => ⟨0, 47, 143, false⟩
  | 49 => ⟨0, 45, 94, false⟩
  | 54 => ⟨0, 0, 39, true⟩
  | 94 => ⟨0, 95, 0, false⟩
  | 95 => ⟨0, 95, 94, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 190 190 := by
  apply packRows labels 95 94 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 190) (by decide) labels packing.x packing.y packing.r
    packing.bounds packing.sep packing.area
#print axioms tiles
end I60000000002148a026e29c75

namespace I3000000000020b0600c51b5cfe
def labels : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 17, 18, 20, 21, 25, 27, 31, 32, 42, 43, 49, 50, 52, 58, 101, 102}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 70, 182, true⟩
  | 3 => ⟨0, 50, 153, true⟩
  | 4 => ⟨0, 68, 185, true⟩
  | 5 => ⟨0, 53, 151, true⟩
  | 6 => ⟨0, 33, 69, false⟩
  | 7 => ⟨0, 50, 157, false⟩
  | 8 => ⟨0, 72, 182, false⟩
  | 11 => ⟨0, 28, 58, false⟩
  | 12 => ⟨0, 58, 151, true⟩
  | 13 => ⟨0, 68, 190, true⟩
  | 15 => ⟨0, 28, 42, true⟩
  | 17 => ⟨0, 40, 58, false⟩
  | 18 => ⟨0, 50, 185, true⟩
  | 20 => ⟨0, 50, 164, true⟩
  | 21 => ⟨0, 81, 182, true⟩
  | 25 => ⟨0, 33, 75, true⟩
  | 27 => ⟨0, 0, 42, false⟩
  | 31 => ⟨0, 70, 151, false⟩
  | 32 => ⟨0, 0, 69, false⟩
  | 42 => ⟨0, 0, 0, false⟩
  | 43 => ⟨0, 58, 58, false⟩
  | 49 => ⟨0, 53, 101, true⟩
  | 50 => ⟨0, 0, 153, true⟩
  | 52 => ⟨0, 0, 101, false⟩
  | 58 => ⟨0, 43, 0, false⟩
  | 101 => ⟨0, 102, 0, false⟩
  | 102 => ⟨0, 102, 101, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem packing : Packing labels 204 204 := by
  apply packRows labels 102 101 row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 204) (by decide) labels packing.x packing.y packing.r
    packing.bounds packing.sep packing.area
#print axioms tiles
end I3000000000020b0600c51b5cfe

theorem shelf_c0000307b3f9e :
    Tiles ((I202a0e92.labels ∪ I1051310c.labels) ∪ ({51} ∪ {52} : Finset ℕ)) :=
  two_square_shelf 51 I202a0e92.packing I1051310c.packing (by decide) (by decide)
#print axioms shelf_c0000307b3f9e

theorem shelf_3000000c07a3dbbf :
    Tiles ((I802a058a4.labels ∪ I40503831b.labels) ∪ ({61} ∪ {62} : Finset ℕ)) :=
  two_square_shelf 61 I802a058a4.packing I40503831b.packing (by decide) (by decide)
#print axioms shelf_3000000c07a3dbbf

theorem shelf_30000008aaa2fd5f :
    Tiles ((I802a05912.labels ∪ Ia802a44d.labels) ∪ ({61} ∪ {62} : Finset ℕ)) :=
  two_square_shelf 61 I802a05912.packing Ia802a44d.packing (by decide) (by decide)
#print axioms shelf_30000008aaa2fd5f

theorem shelf_30000008ab12fcef :
    Tiles ((I8031058a2.labels ∪ Ia802a44d.labels) ∪ ({61} ∪ {62} : Finset ℕ)) :=
  two_square_shelf 61 I8031058a2.packing Ia802a44d.packing (by decide) (by decide)
#print axioms shelf_30000008ab12fcef

theorem shelf_3000000281e91f7ca :
    Tiles ((I200680b142.labels ∪ I818114688.labels) ∪ ({65} ∪ {66} : Finset ℕ)) :=
  two_square_shelf 65 I200680b142.packing I818114688.packing (by decide) (by decide)
#print axioms shelf_3000000281e91f7ca

theorem shelf_3000000283683f77b :
    Tiles ((I200680b142.labels ∪ I830034639.labels) ∪ ({65} ∪ {66} : Finset ℕ)) :=
  two_square_shelf 65 I200680b142.packing I830034639.packing (by decide) (by decide)
#print axioms shelf_3000000283683f77b

theorem shelf_c00000030782bf1e6 :
    Tiles ((I202820d164.labels ∪ I10500b2082.labels) ∪ ({67} ∪ {68} : Finset ℕ)) :=
  two_square_shelf 67 I202820d164.packing I10500b2082.packing (by decide) (by decide)
#print axioms shelf_c00000030782bf1e6

theorem shelf_c000000a03a91fbda :
    Tiles ((I800a813242.labels ∪ I203010c998.labels) ∪ ({67} ∪ {68} : Finset ℕ)) :=
  two_square_shelf 67 I800a813242.packing I203010c998.packing (by decide) (by decide)
#print axioms shelf_c000000a03a91fbda

end W101ShelfWitnesses
