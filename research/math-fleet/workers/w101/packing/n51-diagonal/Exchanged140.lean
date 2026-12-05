/-! Exchange two oblong tiles across a shared edge. The case `gap = 3` trades the labels
`k, k+4` for `k+1, k+3, 2`. The two witnesses below apply this move at `k = 23`
to side-140 packings descended from @yuka30240's inventories. -/

namespace W101Exchange

def InRect (x y w h i j : ℕ) : Prop :=
  x ≤ i ∧ i < x + w ∧ y ≤ j ∧ j < y + h

theorem exchange (k gap x y i j : ℕ) :
    (InRect (x + gap) y (k + 1) k i j ∨
      InRect x (y + k) (k + gap + 1) (k + gap + 2) i j) ↔
    (InRect (x + gap) y (k + 1) (k + 2) i j ∨
      InRect x (y + k + 2) (k + gap + 1) (k + gap) i j ∨
      InRect x (y + k) gap 2 i j) := by
  unfold InRect
  omega

theorem replacement_disjoint (k gap x y i j : ℕ) :
    ¬ (InRect (x + gap) y (k + 1) (k + 2) i j ∧
       InRect x (y + k + 2) (k + gap + 1) (k + gap) i j) ∧
    ¬ (InRect (x + gap) y (k + 1) (k + 2) i j ∧
       InRect x (y + k) gap 2 i j) ∧
    ¬ (InRect x (y + k + 2) (k + gap + 1) (k + gap) i j ∧
       InRect x (y + k) gap 2 i j) := by
  unfold InRect
  omega

#print axioms exchange
#print axioms replacement_disjoint
end W101Exchange

namespace W101Remaining140
open OblongCertificate OMA.S_mo_314229

namespace Inventoryb02ef296efee

def labels : Finset ℕ := {2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 24, 26, 29, 30, 31, 32, 34, 35, 36, 38, 45, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 77, 53, false⟩
  | 3 => ⟨0, 77, 49, true⟩
  | 4 => ⟨0, 68, 95, false⟩
  | 6 => ⟨0, 68, 99, true⟩
  | 7 => ⟨0, 74, 99, false⟩
  | 8 => ⟨0, 73, 91, false⟩
  | 9 => ⟨0, 73, 81, true⟩
  | 10 => ⟨0, 58, 95, true⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 12 => ⟨0, 46, 81, true⟩
  | 14 => ⟨0, 58, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 24 => ⟨0, 80, 30, true⟩
  | 26 => ⟨0, 77, 55, false⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 46, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 45 => ⟨0, 0, 49, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventoryb02ef296efee

namespace Inventoryb02ef296fe66

def labels : Finset ℕ := {2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 26, 29, 30, 31, 32, 34, 35, 36, 38, 45, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 77, 53, false⟩
  | 3 => ⟨0, 77, 49, true⟩
  | 6 => ⟨0, 75, 89, false⟩
  | 7 => ⟨0, 75, 81, true⟩
  | 10 => ⟨0, 72, 95, true⟩
  | 11 => ⟨0, 60, 95, false⟩
  | 12 => ⟨0, 47, 94, false⟩
  | 13 => ⟨0, 46, 81, false⟩
  | 14 => ⟨0, 60, 81, false⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 24 => ⟨0, 80, 30, true⟩
  | 26 => ⟨0, 77, 55, false⟩
  | 29 => ⟨0, 111, 0, true⟩
  | 30 => ⟨0, 80, 0, false⟩
  | 31 => ⟨0, 46, 49, true⟩
  | 32 => ⟨0, 48, 0, true⟩
  | 34 => ⟨0, 47, 106, false⟩
  | 35 => ⟨0, 104, 67, false⟩
  | 36 => ⟨0, 104, 30, true⟩
  | 38 => ⟨0, 82, 102, false⟩
  | 45 => ⟨0, 0, 49, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventoryb02ef296fe66

end W101Remaining140
