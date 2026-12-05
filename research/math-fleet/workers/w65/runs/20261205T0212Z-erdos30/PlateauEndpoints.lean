import FormalConjectures.ErdosProblems.«30»

/-! Exact finite endpoint tests for the two-sided normalized error in Erdős 30. -/

namespace W65.PlateauEndpoints

open Erdos30

private theorem monotone_h : Monotone h := by
  classical
  intro m n hmn
  apply Finset.sup_mono
  intro s hs
  obtain ⟨sub, sidon⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_, sidon⟩
  intro a ha
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp sub ha)
  exact Finset.mem_Icc.mpr ⟨lo, hi.trans hmn⟩

private theorem attainable (B k : ℕ) : ∃ n : ℕ, n = B + 1 ∨ k ≤ h n :=
  ⟨B + 1, Or.inl rfl⟩

/-- First interval large enough for k marks, capped at B+1. -/
noncomputable def entry (B k : ℕ) : ℕ := by
  classical
  exact Nat.find (attainable B k)

theorem entry_le_cap (B k : ℕ) : entry B k ≤ B + 1 := by
  classical
  exact Nat.find_min' (attainable B k) (Or.inl rfl)

theorem entry_le_iff {N B k : ℕ} (hN : N ≤ B) : entry B k ≤ N ↔ k ≤ h N := by
  classical
  constructor
  · intro he
    have hs : entry B k = B + 1 ∨ k ≤ h (entry B k) := Nat.find_spec (attainable B k)
    rcases hs with hs | hs
    · omega
    · exact hs.trans (monotone_h he)
  · intro hk
    exact Nat.find_min' (attainable B k) (Or.inr hk)

theorem plateau_iff {N B k : ℕ} (hN : N ≤ B) :
    h N = k ↔ entry B k ≤ N ∧ N < entry B (k+1) := by
  have hl := entry_le_iff (k := k) hN
  have hr := entry_le_iff (k := k+1) hN
  omega

/-- The signed error divided by N^ε, written as a difference of powers. -/
noncomputable def normalized (k N : ℕ) (ε : ℝ) : ℝ :=
  (k : ℝ) * (N : ℝ) ^ (-ε) - (N : ℝ) ^ ((1:ℝ)/2-ε)

theorem normalized_eq {k N : ℕ} (hN : 0 < N) (ε : ℝ) :
    normalized k N ε = ((k : ℝ) - Real.sqrt N) / (N : ℝ)^ε := by
  have pos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [normalized, Real.rpow_neg pos.le, Real.rpow_sub pos, Real.sqrt_eq_rpow]
  ring

theorem normalized_antitone {a b : ℕ} (k : ℕ) (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ} (he : 0 ≤ ε) (hhalf : ε ≤ 1/2) :
    normalized k b ε ≤ normalized k a ε := by
  have pos : (0:ℝ) < a := by exact_mod_cast ha
  have leab : (a:ℝ) ≤ b := by exact_mod_cast hab
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos pos leab (by linarith)) (by positivity)
  · exact Real.rpow_le_rpow pos.le leab (by linarith)

/-- For each N in [L,B], its two-sided error is bounded by the two endpoint
errors on the same plateau clipped to [L,B]. This includes a plateau still
in progress at B. Both endpoint errors are evaluated at actual interval sizes. -/
theorem normalized_error_le_endpoints {L N B : ℕ} (hL : 0 < L) (lo : L ≤ N) (hi : N ≤ B)
    {ε : ℝ} (he : 0 ≤ ε) (hhalf : ε ≤ 1/2) :
    let a := max L (entry B (h N))
    let b := entry B (h N + 1) - 1
    L ≤ a ∧ a ≤ N ∧ N ≤ b ∧ b ≤ B ∧ h a = h N ∧ h b = h N ∧
      |normalized (h N) N ε| ≤ max |normalized (h a) a ε| |normalized (h b) b ε| := by
  dsimp only
  let a := max L (entry B (h N))
  let b := entry B (h N + 1) - 1
  have ⟨left, right⟩ := (plateau_iff (k := h N) hi).mp rfl
  have cap := entry_le_cap B (h N + 1)
  have La : L ≤ a := le_max_left _ _
  have first : entry B (h N) ≤ a := le_max_right _ _
  have aN : a ≤ N := max_le lo left
  have Nb : N ≤ b := by dsimp [b]; omega
  have bB : b ≤ B := by dsimp [b]; omega
  have before : b < entry B (h N + 1) := by dsimp [b]; omega
  have ha : h a = h N := (plateau_iff (aN.trans hi)).2 ⟨first, aN.trans_lt right⟩
  have hb : h b = h N := (plateau_iff bB).2 ⟨left.trans Nb, before⟩
  change L ≤ a ∧ a ≤ N ∧ N ≤ b ∧ b ≤ B ∧ h a = h N ∧ h b = h N ∧ _
  refine ⟨La, aN, Nb, bB, ha, hb, ?_⟩
  change |normalized (h N) N ε| ≤ max |normalized (h a) a ε| |normalized (h b) b ε|
  rw [ha, hb]
  have up := normalized_antitone (h N) (hL.trans_le La) aN he hhalf
  have down := normalized_antitone (h N) (hL.trans_le lo) Nb he hhalf
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans down)
  · exact up.trans ((le_abs_self _).trans (le_max_left _ _))

#print axioms entry_le_cap
#print axioms entry_le_iff
#print axioms plateau_iff
#print axioms normalized_eq
#print axioms normalized_antitone
#print axioms normalized_error_le_endpoints

end W65.PlateauEndpoints
