namespace Fleet661

open Filter Asymptotics

/-- A divisor chosen separately for each accuracy suffices if the bound on the
unequal configuration includes the reciprocal of that divisor. -/
theorem balanced_littleO_iff_accuracy_dependent_imbalance :
    ((fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ↔
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      (unequalCrossMinimum n (n / H) : ℝ) ≤
        (ε / (H : ℝ)) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  constructor
  · intro h ε hε
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    filter_upwards [h.def hε] with n hn
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖ at hn
    simpa only [Nat.div_one, unequalCrossMinimum_diagonal, Nat.cast_one, div_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))] using hn
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨H,hH,hgood⟩ := h ε hε
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    have hεH : 0 < ε / (H : ℝ) := div_pos hε hHR
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hgood
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hcap : n ≤ n * H := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hH
    have hdiv : n * H / H = n := Nat.mul_div_cancel n hH
    have hval := hN (n * H) (hn.trans hcap)
    rw [hdiv] at hval
    obtain ⟨A,B,ha,hb,hd,hk⟩ := unequalCrossMinimum_attained (n * H) n
    have hmin := minimalCrossDistances_le_of_large_disjoint n A B
      (hcap.trans ha.ge) hb.ge hd
    rw [hk] at hmin
    have hs := erdosScale_le_of_bounded_capacity n (n * H) (H : ℝ) hn2 hcap hHR.le
      (by rw [Nat.cast_mul, mul_comm])
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (unequalCrossMinimum (n * H) n : ℝ) := by exact_mod_cast hmin
      _ ≤ _ := hval
      _ ≤ (ε / (H : ℝ)) * ((H : ℝ) * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hs hεH.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hHR.ne']

end Fleet661
