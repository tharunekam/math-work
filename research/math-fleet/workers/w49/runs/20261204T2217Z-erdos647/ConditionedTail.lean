import FormalConjectures.ErdosProblems.«647»

/-! Finite second-moment transfer for a family of endpoints selected by any prefix
condition. The analytic estimate for the moments is a separate hypothesis. -/

open scoped BigOperators

namespace W49.ConditionedTail

private theorem reciprocal_step (x : ℝ) (hx : 0 ≤ x) :
    1 / (x + 2) ^ 2 + 1 / (x + 2) ≤ 1 / (x + 1) := by
  have h₁ : 0 < x + 1 := by linarith
  have h₂ : 0 < x + 2 := by linarith
  have hden : (x + 1) * (x + 2) ≤ (x + 2) ^ 2 := by
    simpa [pow_two] using
      (mul_le_mul_of_nonneg_right (show x + 1 ≤ x + 2 by linarith) h₂.le)
  have h := one_div_le_one_div_of_le (mul_pos h₁ h₂) hden
  have htel : 1 / ((x + 1) * (x + 2)) + 1 / (x + 2) = 1 / (x + 1) := by
    field_simp [ne_of_gt h₁, ne_of_gt h₂]
    ring
  linarith

private theorem reciprocal_sum (t length : ℕ) :
    (∑ i ∈ Finset.range length, 1 / ((t : ℝ) + (i : ℝ) + 2) ^ 2) +
      1 / ((t : ℝ) + (length : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
  induction length with
  | zero => simp
  | succ j ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    rw [show (t : ℝ) + ((j : ℝ) + 1) + 1 = (t : ℝ) + (j : ℝ) + 2 by ring]
    linarith [reciprocal_step ((t : ℝ) + (j : ℝ)) (by positivity)]

/-- If each shifted second moment over the screened endpoint set is at most M,
the number of endpoints having a real divisor-budget failure at a shift in
[t, t+length) is at most M/(t+1). The failing shift may vary with the endpoint. -/
theorem bad_card_le (screen bad : Finset ℕ) (t length : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hsub : bad ⊆ screen)
    (witness : ∀ n ∈ bad, ∃ i < length,
      t + i + 2 < (n - (t + i)).divisors.card)
    (moment : ∀ i < length,
      (∑ n ∈ screen, (((n - (t + i)).divisors.card : ℝ) ^ 2)) ≤ M) :
    (bad.card : ℝ) ≤ M / ((t : ℝ) + 1) := by
  classical
  let f (n i : ℕ) : ℝ := (((n - (t + i)).divisors.card : ℝ) ^ 2)
  let d (i : ℕ) : ℝ := ((t : ℝ) + (i : ℝ) + 2) ^ 2
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  have hn (n i : ℕ) : 0 ≤ f n i / d i :=
    div_nonneg (sq_nonneg _) (hd i).le
  have pointwise (n : ℕ) (hnb : n ∈ bad) :
      (1 : ℝ) ≤ ∑ i ∈ Finset.range length, f n i / d i := by
    obtain ⟨i, hi, hbad⟩ := witness n hnb
    have hc : (t : ℝ) + (i : ℝ) + 2 ≤ ((n - (t + i)).divisors.card : ℝ) := by
      exact_mod_cast hbad.le
    have power : d i ≤ f n i := by
      dsimp [d, f]
      simpa [pow_two] using
        (mul_self_le_mul_self (show (0 : ℝ) ≤ (t : ℝ) + (i : ℝ) + 2 by positivity) hc)
    have hterm : (1 : ℝ) ≤ f n i / d i :=
      (le_div_iff₀ (hd i)).2 (by simpa using power)
    exact hterm.trans (Finset.single_le_sum (fun j _ => hn n j) (Finset.mem_range.mpr hi))
  have hs :
      (∑ i ∈ Finset.range length, 1 / d i) ≤ 1 / ((t : ℝ) + 1) := by
    have h := reciprocal_sum t length
    have ht : (0 : ℝ) ≤ 1 / ((t : ℝ) + (length : ℝ) + 1) := by positivity
    dsimp [d]
    linarith
  calc
    (bad.card : ℝ) = ∑ _n ∈ bad, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ bad, ∑ i ∈ Finset.range length, f n i / d i :=
      Finset.sum_le_sum pointwise
    _ ≤ ∑ n ∈ screen, ∑ i ∈ Finset.range length, f n i / d i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => Finset.sum_nonneg (fun i _ => hn n i))
    _ = ∑ i ∈ Finset.range length, ∑ n ∈ screen, f n i / d i := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range length, M / d i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (moment i (Finset.mem_range.mp hi)) (hd i).le
    _ = M * (∑ i ∈ Finset.range length, 1 / d i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ M * (1 / ((t : ℝ) + 1)) := mul_le_mul_of_nonneg_left hs hM
    _ = M / ((t : ℝ) + 1) := by ring

end W49.ConditionedTail

#print axioms W49.ConditionedTail.bad_card_le
