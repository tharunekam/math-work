namespace Fleet661

/-- Optimize the explicit construction over the imbalance allowed by the
actual two populations. The exponent is a natural-number square root of a
base-two logarithm, so its cutoff has no real rounding convention. -/
theorem unequalCrossMinimum_discrete_imbalance_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < m →
      1024 ≤ min (n/m) n.sqrt →
      (unequalCrossMinimum n m : ℝ) ≤
        (C/(2:ℝ)^(Nat.sqrt (Nat.log 2 (min (n/m) n.sqrt)/10))) *
          ((n:ℝ)/Real.sqrt (Real.log (n:ℝ))) := by
  obtain ⟨C,hC,N,hbound⟩ := unequalCrossMinimum_uniform_two_power_rate
  refine ⟨C,hC,N,?_⟩
  intro n m hn hm hh
  let H := min (n/m) n.sqrt
  let r := Nat.sqrt (Nat.log 2 H/10)
  have hH : 1024 ≤ H := hh
  have hH0 : H ≠ 0 := by omega
  have hlog : 10 ≤ Nat.log 2 H :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^10 ≤ H from hH)
  have hdiv : 1 ≤ Nat.log 2 H/10 := by omega
  have hr : 0 < r := Nat.sqrt_pos.mpr hdiv
  have hrsq : r^2 ≤ Nat.log 2 H/10 := Nat.sqrt_le' _
  have hmul := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp hrsq
  have hpow : 2^(10*r^2) ≤ H := Nat.pow_le_of_le_log hH0 (by omega)
  have hx : 2^(10*r^2) ≤ n.sqrt := hpow.trans (min_le_right _ _)
  have hsize : (2^(10*r^2) : ℕ)^2 ≤ n :=
    (Nat.pow_le_pow_left hx 2).trans (Nat.sqrt_le' n)
  have hy : 2^(10*r^2) ≤ n/m := hpow.trans (min_le_left _ _)
  have htrim : m ≤ n/2^(10*r^2) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(10*r^2))).mpr
    calc
      m*2^(10*r^2) = 2^(10*r^2)*m := Nat.mul_comm _ _
      _ ≤ n := (Nat.le_div_iff_mul_le hm).mp hy
  obtain ⟨A,B,hA,hB,hAB,hD⟩ :=
    unequalCrossMinimum_attained n (n/2^(10*r^2))
  have hmin : unequalCrossMinimum n m ≤ unequalCrossMinimum n (n/2^(10*r^2)) :=
    (unequalCrossMinimum_le_of_large_masks hA.ge (htrim.trans hB.ge) hAB).trans_eq hD
  have hreal : (unequalCrossMinimum n m : ℝ) ≤
      (unequalCrossMinimum n (n/2^(10*r^2)) : ℝ) := by exact_mod_cast hmin
  exact hreal.trans (hbound r n hr hn hsize)

end Fleet661
