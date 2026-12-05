/-! Exact side-140 witnesses for seven inventories in the N = 48 two-square search.
The numerical inventories are from @yuka30240's LeftToSolve desk note 1114138.
The placements were reconstructed independently on worker W101. Include the
official H1 packing theorem and OblongCertificate.Bridge before this file. -/

namespace W101Side140
open OblongCertificate OMA.S_mo_314229

/-- Completing the complementary inventory of any certified square gives
a witness to the registered problem with exactly two tile sets. -/
theorem finish_of_complement {N : ℕ} (A : Finset ℕ) (sub : A ⊆ Finset.Icc 1 N)
    (first : Tiles A) (second : Tiles (Finset.Icc 1 N \ A)) :
    type_of% @OMA.S_mo_314229.main := by
  let B := Finset.Icc 1 N \ A
  have nonempty : A.Nonempty := by
    obtain ⟨s, hs, x, y, r, fit, cover⟩ := first
    obtain ⟨k, hk, _⟩ := cover 0 hs 0 hs
    exact ⟨k, hk.1⟩
  have disjoint (k : ℕ) (hk : k ∈ B) : k ∉ A := (Finset.mem_sdiff.mp hk).2
  have ne : A ≠ B := by
    obtain ⟨k, hk⟩ := nonempty
    intro eq
    exact disjoint k (eq ▸ hk) hk
  refine ⟨N, {A, B}, ?_, ?_, ?_⟩
  · simp [ne]
  · intro C hc
    rcases Finset.mem_insert.mp hc with he | he
    · subst C
      exact ⟨sub, first⟩
    · have eq := Finset.mem_singleton.mp he
      subst C
      exact ⟨Finset.sdiff_subset, second⟩
  · intro k hk
    by_cases ha : k ∈ A
    · refine ⟨A, ⟨by simp, ha⟩, ?_⟩
      rintro C ⟨hc, hC⟩
      rcases Finset.mem_insert.mp hc with eq | hB
      · exact eq
      · have eq := Finset.mem_singleton.mp hB
        subst C
        exact (disjoint k hC ha).elim
    · have hb : k ∈ B := Finset.mem_sdiff.mpr ⟨hk, ha⟩
      refine ⟨B, ⟨by simp, hb⟩, ?_⟩
      rintro C ⟨hc, hC⟩
      rcases Finset.mem_insert.mp hc with eq | hB
      · subst C
        exact (ha hC).elim
      · exact Finset.mem_singleton.mp hB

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


namespace Inventoryb85378a38206

def labels : Finset ℕ := {2, 3, 10, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 30, 106, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 18 => ⟨0, 30, 49, true⟩
  | 22 => ⟨0, 48, 46, false⟩
  | 24 => ⟨0, 71, 46, true⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventoryb85378a38206

namespace Inventoryca1f8d306822

def labels : Finset ℕ := {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, true⟩
  | 6 => ⟨0, 67, 96, true⟩
  | 12 => ⟨0, 91, 30, false⟩
  | 14 => ⟨0, 91, 16, false⟩
  | 15 => ⟨0, 91, 0, true⟩
  | 21 => ⟨0, 45, 119, false⟩
  | 22 => ⟨0, 45, 96, true⟩
  | 25 => ⟨0, 48, 70, true⟩
  | 27 => ⟨0, 77, 42, true⟩
  | 28 => ⟨0, 48, 42, false⟩
  | 32 => ⟨0, 73, 70, true⟩
  | 33 => ⟨0, 106, 0, false⟩
  | 34 => ⟨0, 105, 106, false⟩
  | 35 => ⟨0, 105, 70, true⟩
  | 36 => ⟨0, 104, 33, true⟩
  | 37 => ⟨0, 67, 103, false⟩
  | 42 => ⟨0, 48, 0, false⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 47 => ⟨0, 0, 49, false⟩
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
end Inventoryca1f8d306822

namespace Inventoryca2f4d306812

def labels : Finset ℕ := {2, 5, 12, 14, 15, 21, 22, 25, 27, 28, 31, 33, 34, 35, 36, 38, 42, 44, 47, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, true⟩
  | 5 => ⟨0, 67, 96, false⟩
  | 12 => ⟨0, 91, 30, false⟩
  | 14 => ⟨0, 91, 0, false⟩
  | 15 => ⟨0, 91, 14, true⟩
  | 21 => ⟨0, 45, 96, false⟩
  | 22 => ⟨0, 45, 117, true⟩
  | 25 => ⟨0, 48, 70, true⟩
  | 27 => ⟨0, 48, 42, true⟩
  | 28 => ⟨0, 75, 42, false⟩
  | 31 => ⟨0, 73, 70, false⟩
  | 33 => ⟨0, 106, 0, false⟩
  | 34 => ⟨0, 105, 70, false⟩
  | 35 => ⟨0, 105, 104, true⟩
  | 36 => ⟨0, 104, 33, true⟩
  | 38 => ⟨0, 67, 101, true⟩
  | 42 => ⟨0, 48, 0, false⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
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
end Inventoryca2f4d306812

namespace Inventoryd853748d820b

def labels : Finset ℕ := {1, 2, 4, 10, 16, 17, 19, 20, 24, 27, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 106, true⟩
  | 4 => ⟨0, 67, 68, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 20 => ⟨0, 50, 48, false⟩
  | 24 => ⟨0, 71, 48, true⟩
  | 27 => ⟨0, 67, 73, false⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventoryd853748d820b

namespace Inventoryd853784d8207

def labels : Finset ℕ := {1, 2, 3, 10, 16, 17, 19, 20, 23, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 106, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 20 => ⟨0, 50, 48, false⟩
  | 23 => ⟨0, 71, 48, false⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventoryd853784d8207

namespace Inventoryfa8017e10c3c

def labels : Finset ℕ := {3, 4, 5, 6, 11, 12, 17, 22, 23, 24, 25, 26, 27, 29, 40, 42, 44, 45, 46, 47, 48}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 45, 96, true⟩
  | 4 => ⟨0, 94, 70, true⟩
  | 5 => ⟨0, 88, 70, false⟩
  | 6 => ⟨0, 88, 63, true⟩
  | 11 => ⟨0, 77, 63, true⟩
  | 12 => ⟨0, 86, 100, true⟩
  | 17 => ⟨0, 77, 45, true⟩
  | 22 => ⟨0, 94, 47, true⟩
  | 23 => ⟨0, 116, 47, false⟩
  | 24 => ⟨0, 48, 75, true⟩
  | 25 => ⟨0, 72, 75, false⟩
  | 26 => ⟨0, 86, 113, true⟩
  | 27 => ⟨0, 112, 113, false⟩
  | 29 => ⟨0, 48, 45, true⟩
  | 40 => ⟨0, 45, 100, false⟩
  | 42 => ⟨0, 98, 70, true⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 45 => ⟨0, 48, 0, false⟩
  | 46 => ⟨0, 94, 0, true⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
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
end Inventoryfa8017e10c3c

namespace Inventoryfa8027e0680c

def labels : Finset ℕ := {3, 4, 12, 14, 15, 22, 23, 24, 25, 26, 27, 30, 40, 42, 44, 45, 46, 47, 48}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 45, 96, true⟩
  | 4 => ⟨0, 94, 70, true⟩
  | 12 => ⟨0, 86, 100, true⟩
  | 14 => ⟨0, 79, 45, false⟩
  | 15 => ⟨0, 79, 59, true⟩
  | 22 => ⟨0, 94, 47, true⟩
  | 23 => ⟨0, 116, 47, false⟩
  | 24 => ⟨0, 48, 75, true⟩
  | 25 => ⟨0, 72, 75, false⟩
  | 26 => ⟨0, 86, 113, true⟩
  | 27 => ⟨0, 112, 113, false⟩
  | 30 => ⟨0, 48, 45, false⟩
  | 40 => ⟨0, 45, 100, false⟩
  | 42 => ⟨0, 98, 70, true⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 45 => ⟨0, 48, 0, false⟩
  | 46 => ⟨0, 94, 0, true⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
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
end Inventoryfa8027e0680c

end W101Side140
