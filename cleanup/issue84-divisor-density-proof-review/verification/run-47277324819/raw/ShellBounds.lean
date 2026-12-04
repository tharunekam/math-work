import PrimeLogBound

/-! Uniform positive multiplicative weight for the two finite prime alternatives. -/

namespace A071324.PrimeShell

open Finset

noncomputable def emptyShellWeight (U V : ℕ) : ℝ :=
  ∏ p ∈ primesBetween U V, (1 - (1 : ℝ) / p)

theorem reciprocalMass_split {U V W : ℕ} (huv : U ≤ V) (hvw : V ≤ W) :
    reciprocalMass U W = reciprocalMass U V + reciprocalMass V W := by
  have he : primesBetween U W = primesBetween U V ∪ primesBetween V W := by
    ext p
    simp only [primesBetween, mem_union, mem_filter, mem_Ioc]
    by_cases hp : p ≤ V <;> grind
  have hd : Disjoint (primesBetween U V) (primesBetween V W) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2)
      (mem_Ioc.mp (mem_filter.mp h2).1).1
  simp only [reciprocalMass, he, sum_union hd]

private theorem le_pow_succ_self {Y : ℕ} (hY : 2 ≤ Y) (C : ℕ) : Y ≤ Y ^ (C+1) := by
  have hpow : 0 < Y ^ C := pow_pos (by omega) C
  simpa only [pow_succ, one_mul] using
    (Nat.mul_le_mul_right Y (show 1 ≤ Y ^ C by omega))

theorem reciprocalMass_power_le (Y C : ℕ) (hY : 2 ≤ Y) :
    reciprocalMass Y (Y ^ (C + 1)) ≤ 2 * ((C + 1 : ℕ) : ℝ) := by
  let U := Y ^ (C+1)
  have hYU : Y ≤ U := le_pow_succ_self hY C
  have hlog : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hsub : primesBetween Y U ⊆ primesBetween 0 U := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, (mem_Ioc.mp hmem).2⟩, hprime⟩
  have h1 : Real.log (Y : ℝ) * reciprocalMass Y U ≤
      ∑ p ∈ primesBetween 0 U, Real.log (p : ℝ) / p := by
    unfold reciprocalMass
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ primesBetween Y U, Real.log (p : ℝ) / p := by
        apply sum_le_sum
        intro p hp
        have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hle := Real.log_le_log (show 0 < (Y : ℝ) by exact_mod_cast (show 0 < Y by omega))
          (show (Y : ℝ) ≤ p by exact_mod_cast hlt.le)
        simpa only [mul_one_div] using div_le_div_of_nonneg_right hle (Nat.cast_nonneg p)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by
        intro p hp _
        have hprime := (mem_filter.mp hp).2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg p))
  have h2 := prime_log_div_sum_le U (hY.trans hYU)
  have hlogU : Real.log (U : ℝ) = ((C + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
    simp only [U, Nat.cast_pow, Real.log_pow]
  rw [hlogU] at h2
  apply (mul_le_mul_iff_right₀ hlog).mp
  change Real.log (Y : ℝ) * reciprocalMass Y U ≤ _
  calc
    _ ≤ _ := h1.trans h2
    _ = _ := by ring

theorem reciprocalMass_tail_le (V : ℕ) (hV : 0 < V) :
    reciprocalMass V (32 * V) ≤ 32 := by
  have hr : 0 < (V : ℝ) := by exact_mod_cast hV
  have hsub : primesBetween V (32 * V) ⊆ Ioc 0 (32 * V) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hprime.pos, (mem_Ioc.mp hmem).2⟩
  calc
    reciprocalMass V (32 * V) ≤ ∑ _p ∈ primesBetween V (32 * V), (1 : ℝ) / V := by
      apply sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hr
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    _ ≤ ∑ _p ∈ Ioc 0 (32 * V), (1 : ℝ) / V :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 32 := by
      simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp

private theorem neg_twice_le_log_one_sub (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    -2*u ≤ Real.log (1-u) := by
  have hv : 0 < 1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  have hfrac : (1-u)⁻¹ - 1 ≤ 2*u := by
    calc
      _ = u / (1-u) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ hv).mpr (by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')])
  linarith

theorem exp_neg_twice_mass_le_weight (U V : ℕ) :
    Real.exp (-2 * reciprocalMass U V) ≤ emptyShellWeight U V := by
  have hu (p : ℕ) (hp : p ∈ primesBetween U V) : (1 : ℝ) / p ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.two_le)
  have hf (p : ℕ) (hp : p ∈ primesBetween U V) : 0 < 1 - (1 : ℝ) / p := by
    linarith [hu p hp]
  have hpos : 0 < emptyShellWeight U V := Finset.prod_pos hf
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  unfold emptyShellWeight reciprocalMass
  rw [Real.log_prod (fun p hp => (hf p hp).ne'), mul_sum]
  apply sum_le_sum
  intro p hp
  exact neg_twice_le_log_one_sub _ (by positivity) (hu p hp)

theorem exists_shell_with_weight (Y C : ℕ) (hY : 2 ≤ Y) :
    ∃ V : ℕ, Y ^ (C+1) < V ∧ (1 : ℝ)/2 ≤ reciprocalMass (Y^(C+1)) V ∧
      reciprocalMass (Y^(C+1)) V ≤ 1 ∧
      Real.exp (-2 * (2 * ((C+1 : ℕ) : ℝ) + 33)) ≤ emptyShellWeight Y (32*V) := by
  let U := Y ^ (C+1)
  have hYU : Y ≤ U := le_pow_succ_self hY C
  obtain ⟨V, hUV, hhalf, hcap⟩ := exists_reciprocalMass_cutoff U (by omega)
  refine ⟨V, hUV, hhalf, hcap, ?_⟩
  have htail := reciprocalMass_tail_le V (by omega)
  have hpow : reciprocalMass Y U ≤ 2 * ((C+1 : ℕ) : ℝ) :=
    reciprocalMass_power_le Y C hY
  have hmass : reciprocalMass Y (32*V) ≤ 2 * ((C+1 : ℕ) : ℝ) + 33 := by
    rw [reciprocalMass_split hYU (by omega : U ≤ 32*V),
      reciprocalMass_split hUV.le (by omega : V ≤ 32*V)]
    linarith
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_twice_mass_le_weight Y (32*V))

end A071324.PrimeShell
