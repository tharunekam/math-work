import OMAStatements.S_mo_361229

namespace ProfiniteDomain.PointBounds

/-- A uniform numerical threshold for the explicit curve-plus-exceptional error. -/
theorem exists_nat_threshold_sqrt_error (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ q : ℕ, M ≤ q →
      C / Real.sqrt (q : ℝ) + D / ((q : ℝ) - 1) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)))
  refine ⟨M, fun q hMq => ?_⟩
  have hlarge : max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) < (q : ℝ) :=
    hM.trans_le (by exact_mod_cast hMq)
  have hq2 : 2 < (q : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hx : (2 * C / ε) ^ 2 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_left _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hy : 2 * D / ε + 1 ≤ (q : ℝ) := by
    calc
      _ ≤ max ((2 * C / ε) ^ 2) (2 * D / ε + 1) := le_max_right _ _
      _ ≤ max 2 (max ((2 * C / ε) ^ 2) (2 * D / ε + 1)) := le_max_right _ _
      _ ≤ _ := hlarge.le
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hcdiv : 0 ≤ 2 * C / ε := by positivity
  have hs : 2 * C / ε ≤ Real.sqrt (q : ℝ) := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg (q : ℝ)]
  have hfirst : C / Real.sqrt (q : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hsqrt).mpr
    have hmul := (div_le_iff₀ hε).mp hs
    nlinarith
  have hsecond : D / ((q : ℝ) - 1) ≤ ε / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
    have hdiv : 2 * D / ε ≤ (q : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀ hε).mp hdiv
    nlinarith
  linarith

end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.exists_nat_threshold_sqrt_error
