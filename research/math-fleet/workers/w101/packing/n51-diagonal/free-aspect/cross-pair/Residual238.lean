import CrossSquares

namespace W101.CrossSquares.Residual238
open OMA.S_mo_314229

private abbrev Row := ℕ × ℕ × Bool

private def ofTable (A : Finset ℕ) (w h bound : ℕ) (row : ℕ → Row)
    (sub : A ⊆ Finset.range bound)
    (fit : ∀ k : Fin bound, (k : ℕ) ∈ A →
      (row k).1 + wd k (row k).2.2 ≤ w ∧ (row k).2.1 + ht k (row k).2.2 ≤ h)
    (sep : ∀ k l : Fin bound, (k : ℕ) ∈ A → (l : ℕ) ∈ A → k ≠ l →
      (row k).1 + wd k (row k).2.2 ≤ (row l).1 ∨ (row l).1 + wd l (row l).2.2 ≤ (row k).1 ∨
      (row k).2.1 + ht k (row k).2.2 ≤ (row l).2.1 ∨ (row l).2.1 + ht l (row l).2.2 ≤ (row k).2.1)
    (area : ∑ k ∈ A, k*(k+1) = w*h) : RectPacking A w h := by
  have small {k : ℕ} (hk : k ∈ A) : k < bound := Finset.mem_range.mp (sub hk)
  refine ⟨fun k => (row k).1,fun k => (row k).2.1,fun k => (row k).2.2,?_,?_,area⟩
  · intro k hk
    exact fit ⟨k,small hk⟩ hk
  · intro k hk l hl ne
    exact sep ⟨k,small hk⟩ ⟨l,small hl⟩ hk hl (fun eq => ne (congrArg Fin.val eq))

def leftLabels : Finset ℕ := {1, 6, 7, 9, 10, 13, 31, 44, 49, 60, 66}

private def leftRow : ℕ → Row
  | 1 => (71, 66, false)
  | 6 => (67, 59, true)
  | 7 => (73, 59, true)
  | 9 => (71, 67, true)
  | 10 => (61, 66, true)
  | 13 => (67, 45, true)
  | 31 => (80, 45, true)
  | 44 => (67, 0, true)
  | 49 => (61, 77, false)
  | 60 => (0, 66, false)
  | 66 => (0, 0, false)
  | _ => (0, 0, true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def leftPacking : RectPacking leftLabels 111 126 :=
  ofTable leftLabels 111 126 67 leftRow (by decide) (by decide +kernel) (by decide +kernel) (by decide)

def rightALabels : Finset ℕ := {3, 5, 8, 12, 17, 29, 46, 50, 62, 64}

private def rightARow : ℕ → Row
  | 3 => (62, 64, true)
  | 5 => (65, 63, false)
  | 8 => (62, 68, false)
  | 12 => (71, 63, true)
  | 17 => (65, 46, false)
  | 29 => (83, 46, true)
  | 46 => (65, 0, false)
  | 50 => (62, 76, true)
  | 62 => (0, 64, true)
  | 64 => (0, 0, false)
  | _ => (0, 0, true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def rightAPacking : RectPacking rightALabels 112 127 :=
  ofTable rightALabels 112 127 65 rightARow (by decide) (by decide +kernel) (by decide +kernel) (by decide)

def rightBLabels : Finset ℕ := {2, 5, 8, 12, 17, 29, 46, 50, 61, 65}

private def rightBRow : ℕ → Row
  | 2 => (62, 66, false)
  | 5 => (65, 63, false)
  | 8 => (62, 68, false)
  | 12 => (71, 63, true)
  | 17 => (65, 46, false)
  | 29 => (83, 46, true)
  | 46 => (65, 0, false)
  | 50 => (62, 76, true)
  | 61 => (0, 66, false)
  | 65 => (0, 0, true)
  | _ => (0, 0, true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def rightBPacking : RectPacking rightBLabels 112 127 :=
  ofTable rightBLabels 112 127 66 rightBRow (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem squareA : Tiles ((leftLabels ∪ {126}) ∪ ({111} ∪ rightALabels)) :=
  cross_tiles leftPacking rightAPacking (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem squareB : Tiles ((leftLabels ∪ {126}) ∪ ({111} ∪ rightBLabels)) :=
  cross_tiles leftPacking rightBPacking (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end W101.CrossSquares.Residual238
