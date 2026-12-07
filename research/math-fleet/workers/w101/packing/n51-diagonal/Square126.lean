/-! Include `packing/certificate/Bridge.lean` first and import the registered
proof of `mo-314229.R1.H1`, which provides `Oblongs314229.tiles_of_packing`. -/
namespace W101Square126
open OblongCertificate OMA.S_mo_314229

def labels : Finset ℕ := {1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 25, 26, 33, 34, 40, 41, 43, 48, 51}

private def placement : ℕ → ℕ × ℕ × Bool
  | 1 => (47, 41, true)
  | 2 => (44, 41, false)
  | 4 => (92, 111, true)
  | 5 => (87, 104, true)
  | 6 => (85, 110, false)
  | 7 => (92, 104, false)
  | 8 => (117, 103, false)
  | 9 => (117, 93, true)
  | 10 => (85, 116, false)
  | 12 => (87, 92, false)
  | 14 => (112, 111, true)
  | 15 => (96, 111, false)
  | 16 => (68, 110, false)
  | 17 => (100, 93, true)
  | 18 => (68, 92, false)
  | 25 => (100, 68, false)
  | 26 => (100, 41, true)
  | 33 => (35, 92, true)
  | 34 => (0, 92, false)
  | 40 => (44, 0, true)
  | 41 => (84, 0, false)
  | 43 => (0, 0, false)
  | 48 => (0, 43, true)
  | 51 => (48, 41, false)
  | _ => (0, 0, true)

private def row (k : ℕ) : Entry 0 :=
  ⟨0, (placement k).1, (placement k).2.1, (placement k).2.2⟩

private theorem small {k : ℕ} (hk : k ∈ labels) : k < 52 := by
  have subset : labels ⊆ Finset.range 52 := by decide
  exact Finset.mem_range.mp (subset hk)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
private theorem bounds : Bounds 51 labels (fun _ => 62) row := by
  unfold Bounds
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3200000 in
private theorem separate : Separated 51 labels row := by
  unfold Separated
  decide

private theorem area : (∑ k ∈ labels, k * (k+1)) = 126 * 126 := by decide

/-- These 24 distinct registered oblongs tile a square, using side 126. -/
theorem tiles : Tiles labels := by
  apply Oblongs314229.tiles_of_packing (s := 126) (by decide) labels
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact bounds ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact separate ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) rfl
  · exact area

#print axioms bounds
#print axioms separate
#print axioms area
#print axioms tiles

end W101Square126
