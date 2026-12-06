/-! Physical oblong squares from published simple imperfect squared-square dissections.
The source edge equations were solved with tile width minus height equal to plus or minus one.
Each proof checks the displayed integral coordinates against the registered oblong definitions.
Source dissection tables: Stuart Anderson, Squaring the Square, orders 21–23. -/

namespace W101ImperfectSquares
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

namespace Anchor114

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 52) (single : ∀ k : Fin 52, (row k).group = 0)
    (hb : Bounds 51 A (fun _ => 56) row)
    (hs : Separated 51 A row) (ha : (∑ k ∈ A, k * (k+1)) = 114 * 114) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 52 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 114) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {2, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 25, 27, 32, 34, 35, 36, 44, 51}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 67, 58, true⟩
  | 6 => ⟨0, 43, 61, true⟩
  | 7 => ⟨0, 70, 28, false⟩
  | 8 => ⟨0, 43, 52, true⟩
  | 9 => ⟨0, 26, 68, false⟩
  | 10 => ⟨0, 70, 35, true⟩
  | 11 => ⟨0, 69, 58, true⟩
  | 12 => ⟨0, 67, 46, false⟩
  | 13 => ⟨0, 36, 68, true⟩
  | 15 => ⟨0, 51, 46, false⟩
  | 16 => ⟨0, 26, 52, false⟩
  | 18 => ⟨0, 51, 28, false⟩
  | 20 => ⟨0, 49, 61, true⟩
  | 25 => ⟨0, 0, 52, false⟩
  | 27 => ⟨0, 51, 0, true⟩
  | 32 => ⟨0, 36, 82, false⟩
  | 34 => ⟨0, 80, 35, true⟩
  | 35 => ⟨0, 78, 0, false⟩
  | 36 => ⟨0, 0, 77, true⟩
  | 44 => ⟨0, 69, 70, false⟩
  | 51 => ⟨0, 0, 0, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 51 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Anchor114

namespace Anchor90

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 38) (single : ∀ k : Fin 38, (row k).group = 0)
    (hb : Bounds 37 A (fun _ => 44) row)
    (hs : Separated 37 A row) (ha : (∑ k ∈ A, k * (k+1)) = 90 * 90) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 38 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 90) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 18, 23, 25, 27, 28, 30, 31, 37}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 41, 75, false⟩
  | 2 => ⟨0, 28, 61, true⟩
  | 3 => ⟨0, 59, 25, false⟩
  | 4 => ⟨0, 37, 33, true⟩
  | 5 => ⟨0, 41, 33, true⟩
  | 6 => ⟨0, 24, 54, true⟩
  | 8 => ⟨0, 37, 25, false⟩
  | 10 => ⟨0, 30, 54, false⟩
  | 12 => ⟨0, 28, 64, false⟩
  | 13 => ⟨0, 46, 25, true⟩
  | 14 => ⟨0, 28, 76, false⟩
  | 15 => ⟨0, 43, 75, false⟩
  | 16 => ⟨0, 24, 38, false⟩
  | 17 => ⟨0, 41, 58, false⟩
  | 18 => ⟨0, 41, 39, true⟩
  | 23 => ⟨0, 0, 38, false⟩
  | 25 => ⟨0, 37, 0, false⟩
  | 27 => ⟨0, 63, 0, true⟩
  | 28 => ⟨0, 0, 61, true⟩
  | 30 => ⟨0, 59, 28, false⟩
  | 31 => ⟨0, 59, 58, true⟩
  | 37 => ⟨0, 0, 0, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 50 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Anchor90

namespace Anchor98

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 41) (single : ∀ k : Fin 41, (row k).group = 0)
    (hb : Bounds 40 A (fun _ => 48) row)
    (hs : Separated 40 A row) (ha : (∑ k ∈ A, k * (k+1)) = 98 * 98) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 41 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 98) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18, 20, 26, 28, 29, 31, 32, 35, 40}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 45, 81, true⟩
  | 2 => ⟨0, 66, 28, false⟩
  | 3 => ⟨0, 32, 67, true⟩
  | 4 => ⟨0, 40, 37, false⟩
  | 5 => ⟨0, 45, 37, true⟩
  | 7 => ⟨0, 27, 60, false⟩
  | 9 => ⟨0, 40, 28, false⟩
  | 10 => ⟨0, 35, 60, true⟩
  | 12 => ⟨0, 32, 71, false⟩
  | 14 => ⟨0, 32, 83, true⟩
  | 15 => ⟨0, 50, 28, false⟩
  | 16 => ⟨0, 46, 81, true⟩
  | 17 => ⟨0, 45, 63, true⟩
  | 18 => ⟨0, 27, 41, true⟩
  | 20 => ⟨0, 45, 43, false⟩
  | 26 => ⟨0, 0, 41, false⟩
  | 28 => ⟨0, 40, 0, false⟩
  | 29 => ⟨0, 69, 0, true⟩
  | 31 => ⟨0, 0, 67, false⟩
  | 32 => ⟨0, 66, 30, true⟩
  | 35 => ⟨0, 62, 63, false⟩
  | 40 => ⟨0, 0, 0, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 50 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Anchor98

namespace Anchor118

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 47) (single : ∀ k : Fin 47, (row k).group = 0)
    (hb : Bounds 46 A (fun _ => 58) row)
    (hs : Separated 46 A row) (ha : (∑ k ∈ A, k * (k+1)) = 118 * 118) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 47 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 118) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 3, 5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 29, 30, 33, 35, 38, 42, 44, 46}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 101, 52, false⟩
  | 3 => ⟨0, 104, 72, false⟩
  | 5 => ⟨0, 103, 66, true⟩
  | 6 => ⟨0, 44, 38, true⟩
  | 8 => ⟨0, 42, 63, true⟩
  | 9 => ⟨0, 108, 66, false⟩
  | 11 => ⟨0, 31, 63, true⟩
  | 13 => ⟨0, 104, 75, false⟩
  | 14 => ⟨0, 103, 52, false⟩
  | 15 => ⟨0, 89, 72, true⟩
  | 16 => ⟨0, 101, 36, false⟩
  | 17 => ⟨0, 83, 36, false⟩
  | 18 => ⟨0, 31, 45, false⟩
  | 19 => ⟨0, 83, 53, false⟩
  | 29 => ⟨0, 89, 88, true⟩
  | 30 => ⟨0, 0, 45, false⟩
  | 33 => ⟨0, 50, 38, true⟩
  | 35 => ⟨0, 83, 0, true⟩
  | 38 => ⟨0, 44, 0, false⟩
  | 42 => ⟨0, 0, 75, true⟩
  | 44 => ⟨0, 0, 0, true⟩
  | 46 => ⟨0, 42, 72, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 50 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Anchor118

namespace Anchor136

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 51) (single : ∀ k : Fin 51, (row k).group = 0)
    (hb : Bounds 50 A (fun _ => 67) row)
    (hs : Separated 50 A row) (ha : (∑ k ∈ A, k * (k+1)) = 136 * 136) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 51 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 136) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

def labels : Finset ℕ := {1, 3, 7, 8, 11, 12, 14, 15, 16, 17, 20, 21, 24, 26, 29, 32, 35, 37, 39, 41, 44, 49, 50}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 50, 50, false⟩
  | 3 => ⟨0, 13, 80, true⟩
  | 7 => ⟨0, 96, 104, true⟩
  | 8 => ⟨0, 13, 72, false⟩
  | 11 => ⟨0, 99, 38, true⟩
  | 12 => ⟨0, 0, 72, false⟩
  | 14 => ⟨0, 96, 50, true⟩
  | 15 => ⟨0, 36, 80, false⟩
  | 16 => ⟨0, 0, 84, true⟩
  | 17 => ⟨0, 78, 95, false⟩
  | 20 => ⟨0, 16, 80, true⟩
  | 21 => ⟨0, 0, 51, false⟩
  | 24 => ⟨0, 78, 112, false⟩
  | 26 => ⟨0, 110, 38, true⟩
  | 29 => ⟨0, 22, 51, false⟩
  | 32 => ⟨0, 103, 104, false⟩
  | 35 => ⟨0, 0, 101, false⟩
  | 37 => ⟨0, 99, 0, true⟩
  | 39 => ⟨0, 96, 65, false⟩
  | 41 => ⟨0, 36, 95, false⟩
  | 44 => ⟨0, 52, 50, true⟩
  | 49 => ⟨0, 50, 0, true⟩
  | 50 => ⟨0, 0, 0, true⟩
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

theorem complete (other : Tiles (Finset.Icc 1 56 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Anchor136

end W101ImperfectSquares
