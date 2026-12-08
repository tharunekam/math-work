import SevenProgressionCommonHigh

open scoped goldenRatio

namespace A154258.SevenProgression

/-- Retain an original term precisely when it is below the common high cut and within
38 exponents of the observed scale. The result is an actual signed relative exponent. -/
def retainedIndex (n m e : ℕ) : Option ℤ :=
  if e < m ∧ n ≤ e + 38 then some ((e:ℤ) - (n:ℤ)) else none

noncomputable def relativePower : Option ℤ → ℝ
  | none => 0
  | some z => φ^z

noncomputable def truncatedCenter (n m s t : ℕ) : ℝ :=
  Real.sqrt 5 * relativePower (retainedIndex n m s) +
    relativePower (retainedIndex n m (2*t))

theorem retained_relative_bounds {n m e : ℕ} (top : m ≤ n+261) {z : ℤ}
    (actual : retainedIndex n m e = some z) :
    -38 ≤ z ∧ z ≤ 260 ∧ z + (n:ℤ) = e := by
  unfold retainedIndex at actual
  split at actual
  next h =>
    have eq := Option.some.inj actual
    omega
  next => contradiction

private theorem lower_power (j : ℕ) : ((8:ℝ)/5)^j ≤ φ^j := by
  have root : (11:ℝ)/5 < Real.sqrt 5 := by
    by_contra! bad
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg 5) bad 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at sq
    norm_num at sq
  have base : (8:ℝ)/5 ≤ φ := by
    change (8:ℝ)/5 ≤ (1 + Real.sqrt 5)/2
    linarith only [root]
  exact pow_le_pow_left₀ (by norm_num) base j

/-- Per-term discarded tail in the original, unnormalized units. -/
theorem tail_power_bound (n m e : ℕ) :
    0 ≤ lowPower m e - φ^n * relativePower (retainedIndex n m e) ∧
    50000000 * (lowPower m e - φ^n * relativePower (retainedIndex n m e)) ≤ φ^n := by
  by_cases high : m ≤ e
  · have miss : ¬e < m := Nat.not_lt.mpr high
    simp [lowPower,high,retainedIndex,miss,relativePower,(pow_pos Real.goldenRatio_pos n).le]
  have low : e < m := Nat.lt_of_not_ge high
  by_cases kept : n ≤ e+38
  · have eq : φ^n * φ^((e:ℤ)-(n:ℤ)) = φ^e := by
      rw [zpow_sub₀ Real.goldenRatio_ne_zero]
      simp only [zpow_natCast]
      field_simp [Real.goldenRatio_ne_zero]
    simp only [lowPower,if_neg high,retainedIndex,low,kept,and_self,if_true,relativePower,eq,
      sub_self,le_refl,mul_zero,true_and]
    exact (pow_pos Real.goldenRatio_pos n).le
  · have miss : ¬(e < m ∧ n ≤ e+38) := fun h => kept h.2
    simp only [lowPower,if_neg high,retainedIndex,if_neg miss,relativePower,mul_zero,sub_zero]
    have wide : e+39 ≤ n := by omega
    have bound : (50000000:ℝ) ≤ φ^39 :=
      (by norm_num : (50000000:ℝ) ≤ ((8:ℝ)/5)^39).trans (lower_power 39)
    have scaled := mul_le_mul_of_nonneg_left bound (pow_pos Real.goldenRatio_pos e).le
    have mono := pow_le_pow_right₀ Real.one_lt_goldenRatio.le wide
    rw [pow_add] at mono
    exact ⟨(pow_pos Real.goldenRatio_pos e).le, by linarith only [scaled,mono]⟩

/-- Each genuine shift, after removing its common high contribution and scaling, lies
within one millionth of its specific finite-field-basis dictionary center. -/
theorem true_row_near_truncated_center {n m s t : ℕ} (large : 35 ≤ n) :
    |(5 * ((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) - originalHigh m s t) / φ^n -
      truncatedCenter n m s t| < 1 / 1000000 := by
  let a := lowPower m s - φ^n * relativePower (retainedIndex n m s)
  let b := lowPower m (2*t) - φ^n * relativePower (retainedIndex n m (2*t))
  obtain ⟨an,ab⟩ := tail_power_bound n m s
  obtain ⟨bn,bb⟩ := tail_power_bound n m (2*t)
  change 0 ≤ a at an
  change 50000000*a ≤ φ^n at ab
  change 0 ≤ b at bn
  change 50000000*b ≤ φ^n at bb
  have root : Real.sqrt 5 ≤ 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),sq_nonneg (Real.sqrt 5-3)]
  have scale : (10000000:ℝ) ≤ φ^n :=
    ((by norm_num : (10000000:ℝ) ≤ ((8:ℝ)/5)^35).trans (lower_power 35)).trans
      (pow_le_pow_right₀ Real.one_lt_goldenRatio.le large)
  have positive := pow_pos Real.goldenRatio_pos n
  have algebra : (5 * ((Nat.fib s : ℝ) + (Nat.fib t : ℝ)^2) - originalHigh m s t) / φ^n -
      truncatedCenter n m s t = (Real.sqrt 5*a+b+binetError s t)/φ^n := by
    rw [binet_original_band_split]
    dsimp [a,b,truncatedCenter,originalLow]
    field_simp [positive.ne']
    ring
  rw [algebra,abs_div,abs_of_pos positive]
  apply (div_lt_iff₀ positive).2
  have lowPos := add_nonneg (mul_nonneg (Real.sqrt_nonneg _) an) bn
  have tr := abs_add_le (Real.sqrt 5*a+b) (binetError s t)
  rw [abs_of_nonneg lowPos] at tr
  have rootBound := mul_le_mul_of_nonneg_right root an
  linarith only [tr,abs_binet_error s t,rootBound,ab,bb,scale]

/-- Seven exact integer shifts in progression force an approximate progression in a single
original phase dictionary. All retained ordinary and squared labels are the actual ones. -/
theorem seven_original_dictionary_reduction (s t : Fin 7 → ℕ) (n : ℕ) (x d : ℝ)
    (large : 35 ≤ n) (nonneg : 0 ≤ d) (step : d < φ^(n+1))
    (arithmetic : ∀ i : Fin 7, (Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2 =
      x + (i.val : ℝ)*d) :
    ∃ j < 15, ∃ base : ℝ, ∀ i : Fin 7,
      |base + (i.val : ℝ)*(5*d/φ^n) - truncatedCenter n (n+36+16*j) (s i) (t i)| <
        1 / 1000000 := by
  obtain ⟨j,jlt,all⟩ := seven_original_rows_common_high s t n x d nonneg step arithmetic
  let m := n+36+16*j
  refine ⟨j,jlt,(5*x-originalHigh m (s 0) (t 0))/φ^n,?_⟩
  intro i
  have near := true_row_near_truncated_center (n := n) (m := m) (s := s i) (t := t i) large
  have high : originalHigh m (s i) (t i) = originalHigh m (s 0) (t 0) := (all i).2.2
  rw [arithmetic i,high] at near
  have reorder : (5*x - originalHigh m (s 0) (t 0))/φ^n + (i.val : ℝ)*(5*d/φ^n) =
      (5*(x+(i.val:ℝ)*d) - originalHigh m (s 0) (t 0))/φ^n := by ring
  rw [reorder]
  exact near

end A154258.SevenProgression
