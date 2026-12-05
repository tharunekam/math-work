namespace Fleet661

open Filter Asymptotics

/-- A uniform gain with one fixed positive fraction of the larger color is
equivalent to the original balanced little-o bound. -/
theorem balanced_littleO_iff_one_fixed_imbalance :
    ((fun n : ℕ => (Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ))
      =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) ↔
    ∃ H : ℕ, 0 < H ∧
      (fun n : ℕ => (unequalCrossMinimum n (n / H) : ℝ))
        =o[atTop] (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  constructor
  · intro h
    refine ⟨1, by decide, ?_⟩
    simpa only [Nat.div_one, unequalCrossMinimum_diagonal] using h
  · rintro ⟨H,hH,h⟩
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hεH : 0 < ε / (H : ℝ) := div_pos hε hHR
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (h.def hεH)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hcap : n ≤ n * H := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hH
    have hdiv : n * H / H = n := Nat.mul_div_cancel n hH
    have hval := hN (n*H) (hn.trans hcap)
    change ‖(unequalCrossMinimum (n*H) (n*H/H) : ℝ)‖ ≤
      ε/(H:ℝ)*‖((n*H:ℕ):ℝ)/Real.sqrt (Real.log ((n*H:ℕ):ℝ))‖ at hval
    rw [hdiv, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))] at hval
    obtain ⟨A,B,ha,hb,hd,hk⟩ := unequalCrossMinimum_attained (n*H) n
    have hmin := minimalCrossDistances_le_of_large_disjoint n A B (hcap.trans ha.ge) hb.ge hd
    rw [hk] at hmin
    have hs := erdosScale_le_of_bounded_capacity n (n*H) (H:ℝ) hn2 hcap hHR.le
      (by rw [Nat.cast_mul, mul_comm])
    change ‖(Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n : ℝ)‖ ≤
      ε * ‖(n : ℝ)/Real.sqrt (Real.log (n : ℝ))‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (unequalCrossMinimum (n*H) n : ℝ) := by exact_mod_cast hmin
      _ ≤ _ := hval
      _ ≤ (ε/(H:ℝ))*((H:ℝ)*((n:ℝ)/Real.sqrt (Real.log (n:ℝ)))) :=
        mul_le_mul_of_nonneg_left hs hεH.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hHR.ne']

end Fleet661
