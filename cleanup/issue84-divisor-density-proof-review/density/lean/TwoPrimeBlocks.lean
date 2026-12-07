import ShellCounts

/-! Two disjoint blocks with small combined avoidance frequency. -/

namespace A382837Density

open A071324.Density A071324.PrimeShell Finset Filter
open scoped Topology BigOperators

theorem emptyShellWeight_le_exp_neg_mass (U V : ℕ) :
    emptyShellWeight U V ≤ Real.exp (-reciprocalMass U V) := by
  have hf (p : ℕ) (hp : p ∈ primesBetween U V) : 0 < 1-(1:ℝ)/p := by
    have hl : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (mem_filter.mp hp).2.two_le)
    linarith
  have hw : 0 < emptyShellWeight U V := Finset.prod_pos hf
  rw [← Real.exp_log hw]
  apply Real.exp_le_exp.mpr
  unfold emptyShellWeight
  rw [Real.log_prod (fun p hp => (hf p hp).ne')]
  calc
    _ ≤ ∑ p ∈ primesBetween U V, -((1:ℝ)/p) := by
      apply sum_le_sum
      intro p hp
      linarith [Real.log_le_sub_one_of_pos (hf p hp)]
    _ = _ := by simp [reciprocalMass]

theorem exists_block_small_avoidance (U : ℕ) (hU : 1 ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ, U < V ∧ emptyShellWeight U V < ε := by
  have grow (k : ℕ) : ∃ V : ℕ, U ≤ V ∧ (k:ℝ)/2 ≤ reciprocalMass U V := by
    induction k with
    | zero => exact ⟨U,le_rfl,by simp [reciprocalMass_eq_zero_of_le (le_refl U)]⟩
    | succ k ih =>
      obtain ⟨W,hUW,hm⟩ := ih
      obtain ⟨V,hWV,hh,_⟩ := exists_reciprocalMass_cutoff W (hU.trans hUW)
      refine ⟨V,hUW.trans hWV.le,?_⟩
      rw [reciprocalMass_split hUW hWV.le, Nat.cast_succ]
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(1+|Real.log ε|))
  obtain ⟨V,hUV,hm⟩ := grow k
  have hpos : 0 < reciprocalMass U V := by linarith [abs_nonneg (Real.log ε)]
  have hUV' : U < V := by
    by_contra! he
    rw [reciprocalMass_eq_zero_of_le he] at hpos
    exact lt_irrefl _ hpos
  refine ⟨V,hUV',?_⟩
  calc
    _ ≤ Real.exp (-reciprocalMass U V) := emptyShellWeight_le_exp_neg_mass U V
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith [neg_abs_le (Real.log ε)])
    _ = ε := Real.exp_log hε

theorem exists_two_blocks_small_avoidance {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ R : ℕ, 1 < R₁ ∧ R₁ < R ∧ ∀ᶠ N in atTop,
      freq (fun n => shellZero 1 R₁ n ∨ shellZero R₁ R n) N < ε := by
  have he : 0 < ε/2 := by linarith
  obtain ⟨R₁,hR₁,h₁⟩ := exists_block_small_avoidance 1 le_rfl he
  obtain ⟨R,hR,h₂⟩ := exists_block_small_avoidance R₁ hR₁.le he
  refine ⟨R₁,R,hR₁,hR,?_⟩
  have h₁' := (tendsto_order.mp (tendsto_shellZero 1 R₁)).2 _ h₁
  have h₂' := (tendsto_order.mp (tendsto_shellZero R₁ R)).2 _ h₂
  filter_upwards [h₁',h₂'] with N ha hb
  have hu := freq_cover (fun n => shellZero 1 R₁ n ∨ shellZero R₁ R n)
    (shellZero 1 R₁) (shellZero R₁ R) N (fun _ _ h => h)
  linarith

theorem two_primes_of_blocks {R₁ R Y n : ℕ} (hR : R₁ ≤ R) (hY : R ≤ Y) (hn : 0 < n)
    (hgood : ¬(shellZero 1 R₁ n ∨ shellZero R₁ R n)) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ b ≤ R ∧ a ∣ smoothPart Y n ∧ b ∣ smoothPart Y n := by
  classical
  have hit (U V : ℕ) (h : ¬shellZero U V n) : ∃ p ∈ primesBetween U V, p ∣ n := by
    by_contra! hnone
    exact h hnone
  obtain ⟨a,ha,hda⟩ := hit 1 R₁ (fun h => hgood (Or.inl h))
  obtain ⟨b,hb,hdb⟩ := hit R₁ R (fun h => hgood (Or.inr h))
  obtain ⟨ia,pa⟩ := mem_filter.mp ha
  obtain ⟨ib,pb⟩ := mem_filter.mp hb
  have haR := (mem_Ioc.mp ia).2
  have hbR := (mem_Ioc.mp ib).2
  exact ⟨a,b,pa,pb,lt_of_le_of_lt haR (mem_Ioc.mp ib).1,hbR,
    (dvd_smoothPart_iff pa.pos ((haR.trans hR).trans hY) hn).mp hda,
    (dvd_smoothPart_iff pb.pos (hbR.trans hY) hn).mp hdb⟩

end A382837Density
