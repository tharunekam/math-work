namespace Fleet661

open Filter Asymptotics

/-- Uniformity in r and n for the explicit unequal planar masks, in the
classical analytic scale of the larger population. -/
theorem unequalCrossMinimum_uniform_two_power_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ r n : ℕ, 0 < r → N ≤ n →
      (2^(10*r^2) : ℕ)^2 ≤ n →
      (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) ≤
        (C/(2:ℝ)^r) * ((n:ℝ)/Real.sqrt (Real.log (n:ℝ))) := by
  classical
  obtain ⟨C₀,hC₀,hbound⟩ := representedNatUpTo_card_isBigO.exists_nonneg
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hbound.bound
  let C : ℝ := 32*(C₀+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,max 4 (N₀^2),?_⟩
  intro r n hr hN hpower
  let q : ℕ := 2^r
  let Y : ℕ := 16*n/q
  have hq : 0 < q := by dsimp [q]; positivity
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hN
  have hN0sq : N₀^2 ≤ n := (le_max_right _ _).trans hN
  have hrex : r ≤ 10*r^2 := by
    calc
      r = r*1 := (mul_one r).symm
      _ ≤ r*r := Nat.mul_le_mul_left r (show 1 ≤ r from hr)
      _ = r^2 := (pow_two r).symm
      _ ≤ 10*r^2 := by omega
  have hqp : q ≤ 2^(10*r^2) := Nat.pow_le_pow_right (by decide : 0 < 2) hrex
  have hq2 : q^2 ≤ n := (Nat.pow_le_pow_left hqp 2).trans hpower
  have hqn : q ≤ n := by
    calc
      q = q*1 := (mul_one q).symm
      _ ≤ q*q := Nat.mul_le_mul_left q (show 1 ≤ q from hq)
      _ = q^2 := (pow_two q).symm
      _ ≤ n := hq2
  have hqY : q ≤ Y := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      q*q = q^2 := (pow_two q).symm
      _ ≤ n := hq2
      _ ≤ 16*n := by omega
  have hsplit : q*Y + 16*n%q = 16*n := Nat.div_add_mod (16*n) q
  have hrem := Nat.mod_lt (16*n) hq
  have hnprod : n ≤ q*Y := by omega
  have hYprod : q*Y ≤ 16*n := by omega
  have hnY : n ≤ Y^2 := hnprod.trans (by
    simpa only [pow_two] using Nat.mul_le_mul_right Y hqY)
  have hY0 : N₀ ≤ Y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hN0sq.trans hnY)
  have hY2 : 2 ≤ Y := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((show (2:ℕ)^2 ≤ n from hn4).trans hnY)
  have hnroot : 0 < Real.sqrt (Real.log (n:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hYroot : 0 < Real.sqrt (Real.log (Y:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < Y from hY2)))
  have hlogs := sqrt_log_le_two_mul_sqrt_log_of_le_sq n Y (by omega) hnY
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hYreal : (q:ℝ)*(Y:ℝ) ≤ 8*(2:ℝ)*(n:ℝ) := by
    calc
      (q:ℝ)*(Y:ℝ) ≤ 16*(n:ℝ) := by exact_mod_cast hYprod
      _ = _ := by ring
  have hbudget : 16*(C₀+1)*2 ≤ (C/(q:ℝ))*(q:ℝ) := by
    rw [div_mul_cancel₀ _ hqr.ne']
    dsimp [C]
    linarith
  have hanalytic : ((representedNatUpTo Y).card : ℝ) ≤
      C₀*((Y:ℝ)/Real.sqrt (Real.log (Y:ℝ))) := by
    have hh := hN₀ Y hY0
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg Y) hYroot.le)] using hh
  obtain ⟨A,B,ha,hb,hd,hk⟩ := explicit_two_power_imbalance_planar_masks r n hr hpower
  have hmin := (unequalCrossMinimum_le_of_large_masks ha.ge hb.ge hd).trans hk
  have hminR : (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) ≤
      ((representedNatUpTo Y).card : ℝ) := by exact_mod_cast hmin
  have hgain := unequal_palette_interpolation_real hC₀ (div_pos hC hqr) hqr
    (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n) (Nat.cast_nonneg Y)
    hnroot hYroot hlogs hYreal hbudget
  have hcast : (q : ℝ) = (2:ℝ)^r := by simp [q]
  rw [← hcast]
  exact hminR.trans (hanalytic.trans hgain)

end Fleet661
