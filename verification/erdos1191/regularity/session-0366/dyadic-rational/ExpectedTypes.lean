import DyadicRationalShell0366

/-!
Independent contracts for the finite rational dyadic shell bridge

These contracts retain the unrestricted cumulative sequence, the finite step
hypotheses for natural subtraction, the initial shell, and the half-open band.
They assert no endpoint-code transport, analytic estimate, or registered result.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DyadicRationalShell0366Expected

theorem cumulative_rat_eq_sum (F : ℕ → ℕ) (k : ℕ) :
    (DyadicShellIdentity7759.cumulative F k : ℚ) / (2 : ℚ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (F j : ℚ) / (2 : ℚ) ^ j :=
  DyadicRationalShell0366.cumulative_rat_eq_sum F k

theorem shell_rat_eq_difference_sum (F : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j, j < k → F j ≤ F (j + 1)) :
    (DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k =
      (F 0 : ℚ) +
        ∑ j ∈ Finset.range k,
          ((F (j + 1) : ℚ) - (F j : ℚ)) / (2 : ℚ) ^ (j + 1) :=
  DyadicRationalShell0366.shell_rat_eq_difference_sum F k hsteps

theorem shell_rat_identity (F : ℕ → ℕ) (k : ℕ)
    (hsteps : ∀ j, j < k → F j ≤ F (j + 1)) :
    2 * ((DyadicShellIdentity7759.shell F k : ℚ) / (2 : ℚ) ^ k) =
      (DyadicShellIdentity7759.cumulative F k : ℚ) / (2 : ℚ) ^ k +
        (F k : ℚ) / (2 : ℚ) ^ k :=
  DyadicRationalShell0366.shell_rat_identity F k hsteps

theorem shell_rat_band_difference (F : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j)
    (hsteps : ∀ r, r < j → F r ≤ F (r + 1)) :
    (DyadicShellIdentity7759.shell F j : ℚ) / (2 : ℚ) ^ j -
        (DyadicShellIdentity7759.shell F i : ℚ) / (2 : ℚ) ^ i =
      (1 / 2 : ℚ) *
          (∑ r ∈ Finset.Ico i j, (F r : ℚ) / (2 : ℚ) ^ r) +
        (F j : ℚ) / (2 : ℚ) ^ j -
        (F i : ℚ) / (2 : ℚ) ^ i :=
  DyadicRationalShell0366.shell_rat_band_difference F i j hij hsteps

end DyadicRationalShell0366Expected
