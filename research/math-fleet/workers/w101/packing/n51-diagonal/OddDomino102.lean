/-! A 102-square obtained by tripling a distinct-scale domino tiling and
splitting each domino into consecutive oblongs. Its complement inside the
52-prefix has area 198 squared. Concatenate the registered H1 packing theorem
and OblongCertificate.Bridge before this source. -/

namespace W101OddDomino52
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
    (subset : A ⊆ Finset.range 53) (single : ∀ k : Fin 53, (row k).group = 0)
    (hb : Bounds 52 A (fun _ => 50) row)
    (hs : Separated 52 A row) (ha : (∑ k ∈ A, k * (k+1)) = 102 * 102) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 53 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 102) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


def labels : Finset ℕ := {2, 3, 5, 6, 8, 9, 14, 15, 17, 18, 20, 21, 23, 24, 29, 30, 32, 33, 38, 39}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 0, 81, true⟩
  | 3 => ⟨0, 2, 81, false⟩
  | 5 => ⟨0, 0, 69, false⟩
  | 6 => ⟨0, 0, 74, true⟩
  | 8 => ⟨0, 24, 39, true⟩
  | 9 => ⟨0, 32, 39, false⟩
  | 14 => ⟨0, 6, 69, true⟩
  | 15 => ⟨0, 20, 69, false⟩
  | 17 => ⟨0, 0, 84, true⟩
  | 18 => ⟨0, 17, 84, false⟩
  | 20 => ⟨0, 0, 48, true⟩
  | 21 => ⟨0, 20, 48, false⟩
  | 23 => ⟨0, 0, 0, false⟩
  | 24 => ⟨0, 0, 23, true⟩
  | 29 => ⟨0, 42, 39, true⟩
  | 30 => ⟨0, 71, 39, false⟩
  | 32 => ⟨0, 36, 69, true⟩
  | 33 => ⟨0, 68, 69, false⟩
  | 38 => ⟨0, 24, 0, true⟩
  | 39 => ⟨0, 62, 0, false⟩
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

theorem complete (other : Tiles (Finset.Icc 1 52 \ labels)) : type_of% @OMA.S_mo_314229.main :=
  finish_of_complement labels (by decide) tiles other

#print axioms tiles
#print axioms complete
end W101OddDomino52
