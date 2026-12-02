module

public import A350417Assembly

@[expose] public section
namespace A350417

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_1 : referenceCheck 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_2 : referenceCheck 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_3 : referenceCheck 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_4 : referenceCheck 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_5 : referenceCheck 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_6 : referenceCheck 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_7 : referenceCheck 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_8 : referenceCheck 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_9 : referenceCheck 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_10 : referenceCheck 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_11 : referenceCheck 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_12 : referenceCheck 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_13 : referenceCheck 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_14 : referenceCheck 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_15 : referenceCheck 15 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_16 : referenceCheck 16 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_17 : referenceCheck 17 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_18 : referenceCheck 18 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_19 : referenceCheck 19 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem referenceCheck_20 : referenceCheck 20 = true := by decide +kernel

theorem referenceChecks_through_20 {n : Nat} (hn : 1 ≤ n ∧ n ≤ 20) : referenceCheck n = true := by
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact referenceCheck_1
  · exact referenceCheck_2
  · exact referenceCheck_3
  · exact referenceCheck_4
  · exact referenceCheck_5
  · exact referenceCheck_6
  · exact referenceCheck_7
  · exact referenceCheck_8
  · exact referenceCheck_9
  · exact referenceCheck_10
  · exact referenceCheck_11
  · exact referenceCheck_12
  · exact referenceCheck_13
  · exact referenceCheck_14
  · exact referenceCheck_15
  · exact referenceCheck_16
  · exact referenceCheck_17
  · exact referenceCheck_18
  · exact referenceCheck_19
  · exact referenceCheck_20

/-- One positive reference check supplies the source maximum at that width. -/
theorem sourceMaximum_of_referenceCheck {n : Nat} (hn : 1 ≤ n ∧ n ≤ 61)
    (checked : referenceCheck n = true) :
    Achievable n (Lower.listedHeight n) ∧ ∀ T, Achievable n T → T ≤ Lower.listedHeight n := by
  refine ⟨Lower.all_lower n hn,?_⟩
  intro T hT
  by_contra! bad
  let H := Lower.listedHeight n+1-n
  have hbase := listed_ge_width n hn
  have hH : 0 < H := by dsimp [H]; omega
  have hab : Achievable n (n+H) := achievable_mono (by dsimp [H]; omega) hT
  obtain ⟨tiles,G⟩ := Event.toGridPacking (by omega) hH hab
  obtain ⟨tr,run,real⟩ := G.exists_eventRun (by omega) hH
  have bounds : ∀ s ∈ (Finset.range n).erase 0, 0 < s ∧ s ≤ n-1 := by
    intro s hs
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hs
    have hs' := Finset.mem_range.mp hm
    omega
  have accepted := Event.verifyRuns_sound (rev := []) bounds checked run
  have mem : (n,H,tr) ∈ Event.layoutCases := by
    apply of_decide_eq_true
    exact accepted
  exact Event.layout_case_impossible mem ⟨tiles,G,real⟩

theorem sourceMaxima_through_20 {n : Nat} (hn : 1 ≤ n ∧ n ≤ 20) :
    Achievable n (Lower.listedHeight n) ∧ ∀ T, Achievable n T → T ≤ Lower.listedHeight n :=
  sourceMaximum_of_referenceCheck (by omega) (referenceChecks_through_20 hn)

#print axioms sourceMaxima_through_20

#print axioms referenceChecks_through_20
end A350417
