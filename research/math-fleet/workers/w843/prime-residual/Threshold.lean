import PrimeResidual
import InghamWindow

/-! The least exponent supplied by the checked Ingham density bound constrains every
sequence of prime-free or primorial-coprime-free intervals. -/

namespace Fleet687.Ingham

open Filter

/-- Every fixed rational exponent above `451/701` bounds the next prime eventually. -/
theorem prime_gap_above_threshold {a b : ℕ} (hb : 0 < b) (above : 451 * b < 701 * a) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ b ≤ n ^ a := by
  have positive : (0 : ℝ) < b := by exact_mod_cast hb
  have threshold : (451 : ℝ) / 701 < (a : ℝ) / b := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 701) positive).2
    have cross : (451 : ℝ) * b < 701 * a := by exact_mod_cast above
    simpa only [mul_comm (701 : ℝ) (a : ℝ)] using cross
  let θ : ℝ := min ((a : ℝ) / b) (2 / 3)
  have narrow : Window θ :=
    window_above_451_over_701 (lt_min threshold (by norm_num)) (min_le_right _ _)
  filter_upwards [narrow, eventually_ge_atTop 1] with n hn one
  obtain ⟨p, prime, lt, gap⟩ := hn.2
  have base : (1 : ℝ) ≤ n := by exact_mod_cast one
  have bound : ((p - n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / b) :=
    gap.trans (Real.rpow_le_rpow_of_exponent_le base (min_le_left _ _))
  have power : ((n : ℝ) ^ ((a : ℝ) / b)) ^ b = (n : ℝ) ^ a := by
    calc
      _ = ((n : ℝ) ^ ((a : ℝ) / b)) ^ (b : ℝ) := (Real.rpow_natCast _ b).symm
      _ = (n : ℝ) ^ (((a : ℝ) / b) * b) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = _ := by rw [div_mul_cancel₀ _ positive.ne', Real.rpow_natCast]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg (p - n) : (0 : ℝ) ≤ _) bound b
  rw [power] at raised
  exact ⟨p, prime, lt, by exact_mod_cast raised⟩

/-- Above a threshold depending only on the fixed ratio, every primorial-coprime-free
interval begins beyond the indicated power of its length, uniformly in the cutoff. -/
theorem obstruction_forces_far_offset {a b : ℕ} (hb : 0 < b) (above : 451 * b < 701 * a) :
    ∀ᶠ s : ℕ in atTop, ∀ x L : ℕ, x ≤ s →
      (¬ ∃ m ∈ Finset.Icc 1 L, (s + m).Coprime (primorial x)) → L ^ b < s ^ a := by
  filter_upwards [PrimeWindows.primorial_window_of_gap hb (prime_gap_above_threshold hb above)]
    with s survivor
  intro x L cutoff blocked
  by_contra! small
  exact blocked (survivor x L cutoff small)

/-- All rational cutoffs between the proved analytic threshold and two thirds preserve
the exact equivalence to the registered first-half primorial residual. -/
theorem canonical_residual_above_threshold {a b : ℕ} (hb : 0 < b)
    (above : 451 * b < 701 * a) (cap : 3 * a ≤ 2 * b) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔ PrimeWindows.FarOffsets a b :=
  PrimeWindows.canonical_residual_iff_far hb cap (prime_gap_above_threshold hb above)

/-- The upper approximants have cross-product exactly one. Their exponents approach
`451/701` from above and yield an explicit family of equivalent canonical residuals. -/
theorem canonical_residual_at_rational_approximants (k : ℕ) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 ↔
      PrimeWindows.FarOffsets (359 + 451 * k) (558 + 701 * k) := by
  apply canonical_residual_above_threshold <;> omega

end Fleet687.Ingham

#print axioms Fleet687.Ingham.prime_gap_above_threshold
#print axioms Fleet687.Ingham.obstruction_forces_far_offset
#print axioms Fleet687.Ingham.canonical_residual_above_threshold
#print axioms Fleet687.Ingham.canonical_residual_at_rational_approximants
