import Mathlib

namespace ProfiniteDomain.FrobeniusCounts

open Filter

/-- The number of fixed points of the n-th power of a permutation having c(f)
cycles of length f, for positive n. The formula uses only divisors of n. -/
def fixedCount (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ f ∈ Finset.range (n + 1), if f ∣ n then f * c f else 0

/-- Two natural numbers strictly within half a unit of the same real number coincide. -/
theorem eq_of_half_errors {a b : ℕ} {z : ℝ}
    (ha : |(a : ℝ) - z| < 1 / 2) (hb : |(b : ℝ) - z| < 1 / 2) : a = b := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hs : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hs : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private theorem periodic_shift (u : ℕ → ℕ) (L : ℕ) (h : ∀ n, u (n + L) = u n)
    (n k : ℕ) : u (n + k * L) = u n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

/-- A common normalized point-count sequence with eventual errors smaller than half
a unit recovers every coefficient of two integer-valued periodic leading terms. -/
theorem periodic_leading_eq (u v : ℕ → ℕ) (z : ℕ → ℝ) (L : ℕ) (hL : 0 < L)
    (hu : ∀ n, u (n + L) = u n) (hv : ∀ n, v (n + L) = v n)
    (eu : ∀ᶠ n in atTop, |(u n : ℝ) - z n| < 1 / 2)
    (ev : ∀ᶠ n in atTop, |(v n : ℝ) - z n| < 1 / 2) : u = v := by
  have both : ∀ᶠ n in atTop, u n = v n := by
    filter_upwards [eu, ev] with n hn hm
    exact eq_of_half_errors hn hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp both
  funext n
  have hlarge : N ≤ n + N * L := by
    have hmul : N ≤ N * L := Nat.le_mul_of_pos_right N hL
    omega
  exact (periodic_shift u L hu n N).symm.trans
    ((hN _ hlarge).trans (periodic_shift v L hv n N))

/-- Positive-degree fixed counts of all powers determine every cycle multiplicity. -/
theorem multiplicities_eq (c d : ℕ → ℕ)
    (h : ∀ n, 0 < n → fixedCount c n = fixedCount d n) :
    ∀ n, 0 < n → c n = d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have curr := h n hn
    simp only [fixedCount, Finset.sum_range_succ, dvd_refl, if_true] at curr
    have prev :
        (∑ j ∈ Finset.range n, if j ∣ n then j * c j else 0) =
        (∑ j ∈ Finset.range n, if j ∣ n then j * d j else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hz : j = 0
      · subst j
        simp
      · rw [ih j (Finset.mem_range.mp hj) (Nat.pos_of_ne_zero hz)]
    rw [prev] at curr
    exact Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel curr)

end ProfiniteDomain.FrobeniusCounts
