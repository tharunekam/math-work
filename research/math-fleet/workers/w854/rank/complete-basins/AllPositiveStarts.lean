import RegisteredBasins

/-! Complete attraction basins and hitting-time classification at arbitrary horizons. -/

namespace W854.Basin

open W854.ExactTerminal

theorem start_le_iterate (k x n : ℕ) : x ≤ (step k)^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_max_left _ _)

theorem fixed_iterate {k t : ℕ} (fixed : step k t = t) (n : ℕ) :
    (step k)^[n] t = t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fixed]

theorem hit_persists {k t x m n : ℕ} (fixed : step k t = t)
    (hit : (step k)^[m] x = t) (later : m ≤ n) : (step k)^[n] x = t := by
  calc
    (step k)^[n] x = (step k)^[(n - m) + m] x := by rw [Nat.sub_add_cancel later]
    _ = (step k)^[n - m] ((step k)^[m] x) := Function.iterate_add_apply _ _ _ _
    _ = t := by rw [hit, fixed_iterate fixed]

theorem all_horizons {k t x : ℕ} (fixed : step k t = t) (rows : List ℕ)
    (table : Checked k t rows) (last : cut t rows rows.length = 1)
    (xpos : 0 < x) (n : ℕ) :
    (step k)^[n] x = t ↔ x ≤ t ∧ cut t rows (min n rows.length) ≤ x := by
  by_cases short : n ≤ rows.length
  · rw [min_eq_left short]
    constructor
    · intro hit
      have bounded : x ≤ t := by simpa only [hit] using start_le_iterate k x n
      exact ⟨bounded, (hits_iff fixed rows table n short xpos bounded).mp hit⟩
    · rintro ⟨bounded, above⟩
      exact (hits_iff fixed rows table n short xpos bounded).mpr above
  · have later : rows.length ≤ n := by omega
    rw [min_eq_right later, last]
    constructor
    · intro hit
      exact ⟨by simpa only [hit] using start_le_iterate k x n, xpos⟩
    · rintro ⟨bounded, positive⟩
      have earlier : (step k)^[rows.length] x = t :=
        (hits_iff fixed rows table rows.length le_rfl xpos bounded).mpr (by simpa only [last] using positive)
      exact hit_persists fixed earlier later

end W854.Basin

namespace W854.CompleteBasins

open W854.Basin W854.ExactTerminal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem everyHorizon16 {x : ℕ} (positive : 0 < x) (n : ℕ) :
    (step 16)^[n] x = 1868322 ↔ x ≤ 1868322 ∧ cut 1868322 cuts16 (min n 183) ≤ x :=
  all_horizons fixed16 cuts16 checked16 (by decide) positive n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem everyHorizon17 {x : ℕ} (positive : 0 < x) (n : ℕ) :
    (step 17)^[n] x = 5439831 ↔ x ≤ 5439831 ∧ cut 5439831 cuts17 (min n 169) ≤ x :=
  all_horizons fixed17 cuts17 checked17 (by decide) positive n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem everyHorizon18 {x : ℕ} (positive : 0 < x) (n : ℕ) :
    (step 18)^[n] x = 13035617 ↔ x ≤ 13035617 ∧ cut 13035617 cuts18 (min n 234) ≤ x :=
  all_horizons fixed18 cuts18 checked18 (by decide) positive n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem everyHorizon19 {x : ℕ} (positive : 0 < x) (n : ℕ) :
    (step 19)^[n] x = 30841311 ↔ x ≤ 30841311 ∧ cut 30841311 cuts19 (min n 231) ≤ x :=
  all_horizons fixed19 cuts19 checked19 (by decide) positive n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharpDeadline16 :
    IsLeast {j : ℕ | ∀ x : ℕ, 0 < x → x ≤ 1868322 → (step 16)^[j] x = 1868322} 183 := by
  constructor
  · intro x positive upper
    apply (everyHorizon16 positive 183).mpr
    refine ⟨upper, ?_⟩
    have last : cut 1868322 cuts16 (min 183 183) = 1 := by decide
    simpa only [last] using positive
  · intro j allStarts
    have one : IsLeast {i : ℕ | (step 16)^[i] 1 = 1868322} 183 :=
      first16 (x := 1) (n := 182) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact one.2 (allStarts 1 (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharpDeadline17 :
    IsLeast {j : ℕ | ∀ x : ℕ, 0 < x → x ≤ 5439831 → (step 17)^[j] x = 5439831} 169 := by
  constructor
  · intro x positive upper
    apply (everyHorizon17 positive 169).mpr
    refine ⟨upper, ?_⟩
    have last : cut 5439831 cuts17 (min 169 169) = 1 := by decide
    simpa only [last] using positive
  · intro j allStarts
    have one : IsLeast {i : ℕ | (step 17)^[i] 1 = 5439831} 169 :=
      first17 (x := 1) (n := 168) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact one.2 (allStarts 1 (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharpDeadline18 :
    IsLeast {j : ℕ | ∀ x : ℕ, 0 < x → x ≤ 13035617 → (step 18)^[j] x = 13035617} 234 := by
  constructor
  · intro x positive upper
    apply (everyHorizon18 positive 234).mpr
    refine ⟨upper, ?_⟩
    have last : cut 13035617 cuts18 (min 234 234) = 1 := by decide
    simpa only [last] using positive
  · intro j allStarts
    have one : IsLeast {i : ℕ | (step 18)^[i] 1 = 13035617} 234 :=
      first18 (x := 1) (n := 233) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact one.2 (allStarts 1 (by decide) (by decide))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharpDeadline19 :
    IsLeast {j : ℕ | ∀ x : ℕ, 0 < x → x ≤ 30841311 → (step 19)^[j] x = 30841311} 231 := by
  constructor
  · intro x positive upper
    apply (everyHorizon19 positive 231).mpr
    refine ⟨upper, ?_⟩
    have last : cut 30841311 cuts19 (min 231 231) = 1 := by decide
    simpa only [last] using positive
  · intro j allStarts
    have one : IsLeast {i : ℕ | (step 19)^[i] 1 = 30841311} 231 :=
      first19 (x := 1) (n := 230) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact one.2 (allStarts 1 (by decide) (by decide))

end W854.CompleteBasins

#print axioms W854.CompleteBasins.everyHorizon16
#print axioms W854.CompleteBasins.everyHorizon17
#print axioms W854.CompleteBasins.everyHorizon18
#print axioms W854.CompleteBasins.everyHorizon19
#print axioms W854.CompleteBasins.sharpDeadline16
#print axioms W854.CompleteBasins.sharpDeadline17
#print axioms W854.CompleteBasins.sharpDeadline18
#print axioms W854.CompleteBasins.sharpDeadline19
