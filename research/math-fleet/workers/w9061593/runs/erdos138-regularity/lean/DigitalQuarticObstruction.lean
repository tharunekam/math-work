import CubicInverseCore

namespace E138Regularity.Higher

/-- A congruence between integer representatives with difference of size less
than the positive modulus is an actual integer equality. -/
theorem short_digit_congruence {D t : ℤ} (positive : 0 < D) (divides : D ∣ t)
    (lower : -D < t) (upper : t < D) : t = 0 := by
  obtain ⟨u, hu⟩ := divides
  rcases lt_trichotomy u 0 with neg | zero | pos
  · have hn : u ≤ -1 := by omega
    have bounded := mul_le_mul_of_nonneg_left hn (le_of_lt positive)
    nlinarith
  · simp [hu, zero]
  · have hp : 1 ≤ u := by omega
    have bounded := mul_le_mul_of_nonneg_left hp (le_of_lt positive)
    nlinarith

/-- The two digits carry no hidden relation inside the specified box, even
though positions in the original group are interpreted modulo p. -/
theorem independent_physical_digits {N p low high : ℤ} (hN : 0 < N) (hp : 0 < p)
    (phys : p ∣ low + N * high)
    (a : -p < low + N * high) (b : low + N * high < p)
    (c : -N < low) (d : low < N) : low = 0 ∧ high = 0 := by
  have eqn := short_digit_congruence hp phys a b
  have divides : N ∣ low := ⟨-high, by nlinarith⟩
  have hz := short_digit_congruence hN divides c d
  have product : N * high = 0 := by linarith
  exact ⟨hz, (mul_eq_zero.mp product).resolve_left (ne_of_gt hN)⟩

/-- Balanced digit labels with a common sub-unit rounding error transfer their
exact signed relation to the chosen physical Fourier frequencies. -/
theorem exact_rounded_frequency_relation {D p b s e : ℤ} (hD : 0 < D)
    (rounding : p * b - D * s = e) (digit_balance : b = 0)
    (lo : -D < e) (hi : e < D) : s = 0 := by
  subst b
  have divides : D ∣ e := ⟨-s, by nlinarith⟩
  have zero := short_digit_congruence hD divides lo hi
  have product : D * s = 0 := by nlinarith
  exact (mul_eq_zero.mp product).resolve_left (ne_of_gt hD)

/-- An ordinary affine line of nonzero slope can hit the same marked
high-digit value at only one low coordinate of the physical interval. -/
theorem affine_line_one_low_digit {K : Type*} [Field K] (a b z v i j : K)
    (slope : a ≠ 0) (left : a * (z + i) + b = v) (right : a * (z + j) + b = v) :
    i = j := by
  have eqn : a * (i - j) = 0 := by linear_combination left - right
  exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left slope)

end E138Regularity.Higher
