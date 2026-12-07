/-! Exact side-140 witnesses for the remaining two inventories of @yuka30240's
LeftToSolve desk note 1114138. W101 reconstructed both placements from the
published labels by an independent geometric search. Include the official H1
packing theorem and OblongCertificate.Bridge before this file. -/

namespace W101Remaining140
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

namespace Inventory7835bc078402

def labels : Finset ℕ := {2, 11, 16, 17, 18, 19, 27, 28, 29, 30, 32, 33, 35, 37, 38, 44, 45, 46, 47}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, false⟩
  | 11 => ⟨0, 90, 101, false⟩
  | 16 => ⟨0, 123, 85, false⟩
  | 17 => ⟨0, 123, 67, true⟩
  | 18 => ⟨0, 47, 30, false⟩
  | 19 => ⟨0, 46, 48, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 48 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end Inventory7835bc078402

namespace Inventoryb02ef4d6cc04

def labels : Finset ℕ := {3, 11, 12, 15, 16, 18, 19, 21, 23, 24, 27, 29, 30, 31, 32, 34, 35, 36, 38, 45, 46, 48}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 77, 49, true⟩
  | 11 => ⟨0, 47, 94, true⟩
  | 12 => ⟨0, 46, 81, true⟩
  | 15 => ⟨0, 65, 33, true⟩
  | 16 => ⟨0, 48, 33, false⟩
  | 18 => ⟨0, 121, 122, false⟩
  | 19 => ⟨0, 121, 102, true⟩
  | 21 => ⟨0, 82, 81, false⟩
  | 23 => ⟨0, 80, 30, false⟩
  | 24 => ⟨0, 58, 81, true⟩
  | 27 => ⟨0, 77, 53, true⟩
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
end Inventoryb02ef4d6cc04

end W101Remaining140
