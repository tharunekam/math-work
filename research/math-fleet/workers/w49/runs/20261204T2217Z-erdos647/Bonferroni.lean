import FormalConjectures.ErdosProblems.«647»

/-! Finite Bonferroni inequalities for the binomial generating function.
The sieve can use the explicit sums at r equal to the number of marked primes. -/

open scoped BigOperators

namespace W49.Bonferroni

/-- The degree-h truncation of the binomial expansion of (1-u)^r. -/
def truncation (r h : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (h + 1), (r.choose j : ℝ) * (-u) ^ j

@[simp] theorem truncation_zero_degree (r : ℕ) (u : ℝ) :
    truncation r 0 u = 1 := by
  simp [truncation]

theorem truncation_succ_degree (r h : ℕ) (u : ℝ) :
    truncation r (h + 1) u =
      truncation r h u + (r.choose (h + 1) : ℝ) * (-u) ^ (h + 1) := by
  unfold truncation
  rw [Finset.sum_range_succ]

@[simp] theorem truncation_zero_trials (h : ℕ) (u : ℝ) :
    truncation 0 h u = 1 := by
  induction h with
  | zero => exact truncation_zero_degree 0 u
  | succ h ih =>
    rw [truncation_succ_degree, ih, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ h)]
    simp

/-- The signed boundary term in this recurrence controls the truncation error. -/
theorem truncation_succ_trials (r h : ℕ) (u : ℝ) :
    truncation (r + 1) h u =
      (1 - u) * truncation r h u + u * (r.choose h : ℝ) * (-u) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [truncation_succ_degree (r + 1) h, truncation_succ_degree r h, ih,
      Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

theorem truncation_exact (r h : ℕ) (u : ℝ) :
    r ≤ h → truncation r h u = (1 - u) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    rw [truncation_succ_trials, Nat.choose_eq_zero_of_lt (by omega : r < h),
      ih (by omega), pow_succ']
    simp

private theorem even_power_nonnegative (u : ℝ) (m : ℕ) : 0 ≤ (-u) ^ (2 * m) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg (-u)) m

/-- The even truncation gives an upper bound, including for 2m > r. -/
theorem even_upper (r m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1 - u) ^ r ≤ truncation r (2 * m) u := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsign : 0 ≤ u * (r.choose (2 * m) : ℝ) * (-u) ^ (2 * m) :=
      mul_nonneg (mul_nonneg hu (Nat.cast_nonneg _)) (even_power_nonnegative u m)
    rw [pow_succ', truncation_succ_trials]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu')).trans
      (le_add_of_nonneg_right hsign)

/-- The odd truncation gives a lower bound, including for 2m+1 > r. -/
theorem odd_lower (r m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    truncation r (2 * m + 1) u ≤ (1 - u) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (-u) ^ (2 * m + 1) ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (even_power_nonnegative u m) (neg_nonpos.mpr hu)
    have hsign : u * (r.choose (2 * m + 1) : ℝ) * (-u) ^ (2 * m + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu (Nat.cast_nonneg _)) hpow
    rw [truncation_succ_trials, pow_succ' (1 - u)]
    exact (add_le_of_nonpos_right hsign).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu'))

/-- The exact pair of finite sums used in the sieve, with no parity predicates. -/
theorem binomial_bounds (r m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∑ j ∈ Finset.range (2 * m + 1 + 1), (r.choose j : ℝ) * (-u) ^ j)
        ≤ (1 - u) ^ r ∧
      (1 - u) ^ r ≤
        ∑ j ∈ Finset.range (2 * m + 1), (r.choose j : ℝ) * (-u) ^ j :=
  ⟨odd_lower r m u hu hu', even_upper r m u hu hu'⟩

/-- Expanding the binomial coefficient via the actual j-subsets of the marked
primes. The pool may be any finite set containing the marked set. -/
theorem marked_subset_expansion {α : Type*} [DecidableEq α]
    (pool marked : Finset α) (hsub : marked ⊆ pool) (h : ℕ) (u : ℝ) :
    truncation marked.card h u =
      ∑ j ∈ Finset.range (h + 1), ∑ s ∈ pool.powersetCard j,
        if s ⊆ marked then (-u) ^ j else 0 := by
  classical
  unfold truncation
  apply Finset.sum_congr rfl
  intro j _
  have filtered :
      (pool.powersetCard j).filter (fun s => s ⊆ marked) = marked.powersetCard j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun hs => ⟨hs.2, hs.1.2⟩, fun hs => ⟨⟨hs.1.trans hsub, hs.2⟩, hs.1⟩⟩
  rw [← Finset.sum_filter, filtered]
  simp [Finset.card_powersetCard, nsmul_eq_mul]

#print axioms W49.Bonferroni.marked_subset_expansion
#print axioms W49.Bonferroni.truncation_zero_degree
#print axioms W49.Bonferroni.truncation_succ_degree
#print axioms W49.Bonferroni.truncation_zero_trials
#print axioms W49.Bonferroni.truncation_succ_trials
#print axioms W49.Bonferroni.truncation_exact
#print axioms W49.Bonferroni.even_upper
#print axioms W49.Bonferroni.odd_lower
#print axioms W49.Bonferroni.binomial_bounds

end W49.Bonferroni
