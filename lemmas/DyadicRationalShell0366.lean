import Mathlib
import DyadicShellIdentity7759

/-!
Rational transport of the released finite dyadic shell arithmetic.

Session `sess-20261211-2239-0366` supplies the rational normalization and the
finite half-open band identity. The underlying mathematics and original
interfaces belong to W96/W9061606, 3727, 6b31, and 7759. The frozen natural
definitions retain the initial shell F(0), and natural subtraction is cast
only under the required finite step inequality. No positivity or global
monotonicity hypothesis is added. This is finite research support, not a
registered H2 or root result, and does not identify any endpoint Finsets.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DyadicRationalShell0366

open Finset

private theorem cumulative_rat_step (F : ℕ → ℕ) (k : ℕ) :
    (DyadicShellIdentity7759.cumulative F (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) =
      (DyadicShellIdentity7759.cumulative F k : ℚ) / (2 : ℚ) ^ k +
        (F (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) := by
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k htwo
  simp only [DyadicShellIdentity7759.cumulative, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, pow_succ]
  field_simp [hpow, htwo] <;> ring

/-- Rational normalization of the inclusive cumulative prefix, without any
monotonicity or positivity assumption. -/
theorem cumulative_rat_eq_sum (F : ℕ → ℕ) (k : ℕ) :
    (DyadicShellIdentity7759.cumulative F k : ℚ) / (2 : ℚ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (F j : ℚ) / (2 : ℚ) ^ j := by
  induction k with
  | zero => simp [DyadicShellIdentity7759.cumulative]
  | succ k ih =>
      rw [cumulative_rat_step, Finset.sum_range_succ, ih]

private theorem shell_rat_step (F : ℕ → ℕ) (k : ℕ)
    (hstep : F k ≤ F (k + 1)) :
    (DyadicShellIdentity7759.shell F (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1) =
      (DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k +
        ((F (k + 1) : ℚ) - (F k : ℚ)) / (2 : ℚ) ^ (k + 1) := by
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k htwo
  simp only [DyadicShellIdentity7759.shell, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub hstep, pow_succ]
  field_simp [hpow, htwo] <;> ring

/-- The initial shell is kept explicitly; only the finitely many increments
through k require monotonicity, to justify casting natural subtraction. -/
theorem shell_rat_eq_difference_sum (F : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j, j < k → F j ≤ F (j + 1)) :
    (DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k =
      (F 0 : ℚ) +
        ∑ j ∈ Finset.range k,
          ((F (j + 1) : ℚ) - (F j : ℚ)) / (2 : ℚ) ^ (j + 1) := by
  induction k with
  | zero => simp [DyadicShellIdentity7759.shell]
  | succ k ih =>
      have hprev : ∀ j, j < k → F j ≤ F (j + 1) :=
        fun j hj => hsteps j (Nat.lt_trans hj (Nat.lt_succ_self k))
      rw [shell_rat_step F k (hsteps k (Nat.lt_succ_self k)),
        ih hprev, Finset.sum_range_succ]
      ring

/-- Exact normalized identity 2 W_k = T_k + a_k, with finite monotonicity. -/
theorem shell_rat_identity (F : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j, j < k → F j ≤ F (j + 1)) :
    2 * ((DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k) =
      (DyadicShellIdentity7759.cumulative F k : ℚ) / (2 : ℚ) ^ k +
        (F k : ℚ) / (2 : ℚ) ^ k := by
  have hcast : (2 : ℚ) * (DyadicShellIdentity7759.shell F k : ℚ) =
      (DyadicShellIdentity7759.cumulative F k : ℚ) + (F k : ℚ) := by
    exact_mod_cast DyadicShellIdentity7759.shell_identity_of_steps F k hsteps
  calc
    2 * ((DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k) =
        ((2 : ℚ) * (DyadicShellIdentity7759.shell F k : ℚ)) / (2 : ℚ) ^ k := by
          ring
    _ = _ := by rw [hcast, add_div]

/-- Finite half-open band identity, including the coincident-endpoint and
zero-profile cases. No monotonicity beyond the final horizon is assumed. -/
theorem shell_rat_band_difference (F : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j)
    (hsteps : ∀ r, r < j → F r ≤ F (r + 1)) :
    (DyadicShellIdentity7759.shell F j : ℚ) / (2 : ℚ) ^ j -
        (DyadicShellIdentity7759.shell F i : ℚ) / (2 : ℚ) ^ i =
      (1 / 2 : ℚ) *
          (∑ r ∈ Finset.Ico i j, (F r : ℚ) / (2 : ℚ) ^ r) +
        (F j : ℚ) / (2 : ℚ) ^ j -
        (F i : ℚ) / (2 : ℚ) ^ i := by
  have hi := shell_rat_identity F i
    (fun r hr => hsteps r (Nat.lt_of_lt_of_le hr hij))
  have hj := shell_rat_identity F j hsteps
  rw [cumulative_rat_eq_sum] at hi hj
  have hprefix :
      (∑ r ∈ Finset.range (j + 1), (F r : ℚ) / (2 : ℚ) ^ r) -
          (∑ r ∈ Finset.range (i + 1), (F r : ℚ) / (2 : ℚ) ^ r) =
        (∑ r ∈ Finset.Ico i j, (F r : ℚ) / (2 : ℚ) ^ r) +
          (F j : ℚ) / (2 : ℚ) ^ j - (F i : ℚ) / (2 : ℚ) ^ i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_Ico_eq_sub (fun r => (F r : ℚ) / (2 : ℚ) ^ r) hij]
    ring
  linarith only [hi, hj, hprefix]

end DyadicRationalShell0366
