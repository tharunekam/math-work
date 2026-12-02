module
public import A350417NumericAssembly
public import A350417MiddleChecks
@[expose] public section

/-! Exact geometric maxima through width33. The whole61-width result remains
conditional on checked evaluations at widths34..61. -/

namespace A350417

theorem packedChecks_21_through_33 {n : Nat} (hn : 21 ≤ n ∧ n ≤ 33) :
    packedCheck n = true := by
  have cases : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width21
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width22
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width23
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width24
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width25
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width26
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width27
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width28
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width29
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width30
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width31
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width32
  · rw [packedCheck_empty_eq (by decide)]
    exact Event.Numeric.Middle.width33

theorem sourceMaximum_of_packedCheck {n : Nat} (hn : 1 ≤ n ∧ n ≤ 61)
    (checked : packedCheck n = true) :
    Achievable n (Lower.listedHeight n) ∧ ∀ T, Achievable n T → T ≤ Lower.listedHeight n := by
  refine ⟨Lower.all_lower n hn, ?_⟩
  intro T hT
  by_contra! bad
  let H := Lower.listedHeight n+1-n
  have hbase := listed_ge_width n hn
  have hH : 0 < H := by dsimp [H]; omega
  have hab : Achievable n (n+H) := achievable_mono (by dsimp [H]; omega) hT
  obtain ⟨tiles, G⟩ := Event.toGridPacking (by omega) hH hab
  obtain ⟨trace, run, real⟩ := G.exists_eventRun (by omega) hH
  exact Event.layout_case_impossible (packedCheck_sound (by omega) checked run)
    ⟨tiles, G, real⟩

theorem sourceMaxima_through_33 {n : Nat} (hn : 1 ≤ n ∧ n ≤ 33) :
    Achievable n (Lower.listedHeight n) ∧ ∀ T, Achievable n T → T ≤ Lower.listedHeight n := by
  by_cases small : n ≤ 20
  · exact sourceMaxima_through_20 ⟨hn.1, small⟩
  · exact sourceMaximum_of_packedCheck (by omega) (packedChecks_21_through_33 (by omega))

def FinalRemainingPackedChecks : Prop :=
  ∀ n : Nat, 34 ≤ n ∧ n ≤ 61 → packedCheck n = true

theorem all_source_maxima_of_final_remaining (remaining : FinalRemainingPackedChecks) :
    AllSourceMaxima := by
  apply all_source_maxima_of_remaining_packed_checks
  intro n hn
  by_cases middle : n ≤ 33
  · exact packedChecks_21_through_33 ⟨hn.1, middle⟩
  · exact remaining n ⟨by omega, hn.2⟩

#print axioms packedChecks_21_through_33
#print axioms sourceMaxima_through_33
#print axioms all_source_maxima_of_final_remaining
end A350417
