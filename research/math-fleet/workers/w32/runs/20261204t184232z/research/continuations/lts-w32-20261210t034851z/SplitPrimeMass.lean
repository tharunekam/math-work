namespace Fleet661

open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology BigOperators

/-- Adapt the already verified 3 mod 4 residue-class divergence argument to 1 mod 4. -/
theorem not_summable_prime_one_mod_four_reciprocals :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 4 = 1 then 1 / (n : ℝ) else 0) := by
  classical
  intro hsum
  let a : ZMod 4 := 1
  let V : ℕ → ℝ := residueClass a
  let w : ℕ → ℝ := fun n => if n.Prime ∧ n % 4 = 1 then 1 / (n : ℝ) else 0
  let e : ℕ → ℝ := fun n => (if n.Prime then 0 else V n) / (n : ℝ)
  let F : ℝ → ℕ → ℝ := fun t n => t * (V n / (n : ℝ) ^ (1 + t))
  have hV (n : ℕ) : 0 ≤ V n := residueClass_nonneg a n
  have hw : Summable w := hsum
  have he : Summable e := summable_residueClass_non_primes_div a
  have hmem (n : ℕ) : (n : ZMod 4) = a ↔ n % 4 = 1 := by
    simpa only [a, Nat.cast_ofNat, Nat.reduceMod] using ZMod.natCast_eq_natCast_iff' n 1 4
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpoint (n : ℕ) : Tendsto (fun t => F t n) (𝓝[>] 0) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, V]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : ContinuousAt (fun t : ℝ => t * (V n / (n : ℝ) ^ (1 + t))) 0 := by
      fun_prop (disch := positivity)
    simpa only [F, zero_mul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n, ‖F t n‖ ≤ w n + e n := by
    filter_upwards [htpos, htlt] with t ht ht'
    intro n
    have hF : 0 ≤ F t n := mul_nonneg ht.le (div_nonneg (hV n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    by_cases hp : n.Prime
    · by_cases hr : n % 4 = 1
      · have hlog : V n ≤ Real.log (n : ℝ) := (residueClass_le a n).trans vonMangoldt_le_log
        have hn : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        calc
          F t n ≤ t * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + t)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hn.le _)) ht.le
          _ ≤ 1 / (n : ℝ) := ap_scaled_log_le_inv hn
          _ = w n + e n := by simp [w, e, hp, hr]
      · have hnot : (n : ZMod 4) ≠ a := fun hh => hr ((hmem n).mp hh)
        have hz : V n = 0 := by
          apply Set.indicator_of_notMem
          exact hnot
        simp [F, w, e, hp, hr, hz]
    · simp only [w, e, hp, false_and, ↓reduceIte, zero_add]
      by_cases hn : n = 0
      · subst n
        simp [F, V]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hden : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + t by linarith))
      calc
        F t n ≤ V n / (n : ℝ) ^ (1 + t) :=
          mul_le_of_le_one_left (div_nonneg (hV n) (Real.rpow_nonneg hn'.le _)) ht'.le
        _ ≤ V n / (n : ℝ) := div_le_div_of_nonneg_left (hV n) hn' hden
  have hlim : Tendsto (fun t => ∑' n, F t n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
        (bound := fun n => w n + e n) (hw.add he) hpoint hdom)
  have hunit : IsUnit a := by
    change IsUnit (1 : ZMod 4)
    exact isUnit_one
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound hunit
  have hlin : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : ℝ => C) (𝓝[>] 0) (𝓝 C) := tendsto_const_nhds
    have hmul : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 ((0:ℝ)*C)) := hid.mul hconst
    simpa only [zero_mul] using hmul
  have hfinal : Tendsto (fun t => (∑' n, F t n) + t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using hlim.add hlin
  have hbad : (Nat.totient 4 : ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto hfinal
    filter_upwards [htpos, htlt] with t ht ht'
    have hx : 1 + t ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hh := hC hx
    rw [add_sub_cancel_left] at hh
    have hh' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hh)
    simp only [F, tsum_mul_left]
    dsimp only [V]
    linarith [hh']
  norm_num [show Nat.totient 4 = 2 by decide] at hbad

theorem exists_prime_one_mod_four_reciprocal_sum_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧ C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => if p.Prime ∧ p % 4 = 1 then 1 / (p : ℝ) else 0
  have hn : ¬ Summable w := not_summable_prime_one_mod_four_reciprocals
  have hw : 0 ≤ w := by
    intro n
    dsimp only [w]
    split <;> positivity
  have hu : ∃ T : Finset ℕ, C < ∑ n ∈ T, w n := by
    by_contra! hh
    exact hn (summable_of_sum_le hw hh)
  obtain ⟨T, hT⟩ := hu
  refine ⟨T.filter (fun p => p.Prime ∧ p % 4 = 1), fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  simpa only [Finset.sum_filter] using hT


/-- Split-prime reciprocal mass remains unbounded above an arbitrary threshold. -/
theorem exists_split_prime_tail_reciprocal_sum_gt (M : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ M < p) ∧
      C < ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => 1 / (p : ℝ)
  obtain ⟨T,hT,hlarge⟩ :=
    exists_prime_one_mod_four_reciprocal_sum_gt (C + ∑ p ∈ Finset.range (M+1), w p)
  let S := T.filter (fun p => M<p)
  let R := T.filter (fun p => ¬ M<p)
  have hsub : R ⊆ Finset.range (M+1) := by
    intro p hp
    have hle := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  have hsmall : (∑ p ∈ R, w p) ≤ ∑ p ∈ Finset.range (M+1), w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [w]; positivity)
  have hsplit : (∑ p ∈ S, w p) + (∑ p ∈ R, w p) = ∑ p ∈ T, w p := by
    dsimp [S,R]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : M<p <;> simp [h]
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hp
    exact ⟨(hT p ht).1,(hT p ht).2,hm⟩
  · change C < ∑ p ∈ S, w p
    change C + (∑ p ∈ Finset.range (M+1), w p) < ∑ p ∈ T, w p at hlarge
    linarith only [hlarge,hsmall,hsplit]

/-- The weighted mass needed by the multiblock construction can be made
arbitrarily large beyond any prescribed prime threshold. -/
theorem exists_split_prime_tail_weighted_mass_gt (M : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ M < p) ∧
      C < ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨S,hS,hs⟩ :=
    exists_split_prime_tail_reciprocal_sum_gt M (C / Real.log 2)
  refine ⟨S,hS,?_⟩
  calc
    C < (∑ p ∈ S, 1 / (p : ℝ)) * Real.log 2 := (div_lt_iff₀ hlog).mp hs
    _ = ∑ p ∈ S, (1 / (p : ℝ)) * Real.log 2 := (Finset.sum_mul ..).symm
    _ ≤ ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hS p hp).1.two_le
      have hp0 : 0 ≤ (p:ℝ) := by positivity
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2) hp2
      calc
        (1 / (p:ℝ)) * Real.log 2 = Real.log 2 / (p:ℝ) := by ring
        _ ≤ Real.log (p:ℝ) / (p:ℝ) := div_le_div_of_nonneg_right h hp0

end Fleet661
