import SevenGridLink
import Mathlib.Algebra.Order.Archimedean.Basic

open scoped goldenRatio
namespace A154258.SevenGrid

/-- The two finite parity certificates used to rule out a chord. -/
def BothPhasesExclude : Prop :=
  ∀ (ph : Fin 2) (y z u v w : ℕ),
    GridPoint ph.val y → GridPoint ph.val z → GridPoint ph.val u →
    GridPoint ph.val v → GridPoint ph.val w →
    y + 299992 ≤ z → z ≤ y + 486008 →
    Within y z 1 u → Within y z 2 v → Within y z 3 w → False

private theorem phi_35 : φ ^ 35 < (30000000 : ℝ) := by
  have h := value_signed (i := 74) (by decide) (by decide)
  rw [show ((74 : ℕ) : ℤ) - 39 = ((35 : ℕ) : ℤ) by decide, zpow_natCast] at h
  have c : coeff 74 = (5702887, 9227465) := by decide +kernel
  rw [← h, value, c]
  push_cast
  linarith only [Real.goldenRatio_lt_two]

/-- For large integral steps the analytic exclusion holds even with zero Fibonacci indices. -/
theorem no_large_natural_rows (phases : BothPhasesExclude) (s t : Fin 7 → ℕ)
    (x d : ℕ) (large : 30000000 < d)
    (rows : ∀ h : Fin 7, Nat.fib (s h) + Nat.fib (t h) ^ 2 = x + h.val * d) : False := by
  have dx : (30000000 : ℝ) < d := by exact_mod_cast large
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ d by linarith) Real.one_lt_goldenRatio
  have n35 : 35 ≤ n := by
    by_contra! lower
    have mono := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show n+1 ≤ 35 by omega)
    linarith only [mono, phi_35, hi, dx]
  apply large_seven_from_two_phases s t n (x : ℝ) (d : ℝ) n35 lo hi _ phases
  intro h
  exact_mod_cast rows h

/-- A fixed summand cannot occur in all seven representations on such a progression. -/
theorem no_large_shared_summand (phases : BothPhasesExclude) (p x d : ℕ)
    (large : 30000000 < d)
    (rows : ∀ h : Fin 7, ∃ s t : ℕ, p + Nat.fib s + Nat.fib t ^ 2 = x + h.val * d) : False := by
  choose s t eq using rows
  have first := eq (0 : Fin 7)
  have px : p ≤ x := by
    simp only [Fin.val_zero, zero_mul, add_zero] at first
    omega
  apply no_large_natural_rows phases s t (x-p) d large
  intro h
  have owns := eq h
  omega

#print axioms no_large_natural_rows
#print axioms no_large_shared_summand
end A154258.SevenGrid
