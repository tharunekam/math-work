import FleetHelpers.ComputableExtremal
import FleetHelpers.DensityError

namespace FleetHelpers.Erdos712

/-- The density of the exact finite search as a computable rational. -/
def finiteSearchDensity (n k r : ℕ) : ℚ :=
  (finiteCliqueSearch n r k : ℚ) / (n.choose r : ℚ)

theorem finiteSearchDensity_cast (n k r : ℕ) :
    (finiteSearchDensity n k r : ℝ) = edgeDensity n k r := by
  simp [finiteSearchDensity, finiteCliqueSearch_eq, edgeDensity]

/-- An order for which the finite-density error is strictly less than `1/q`. -/
def approximationOrder (r q : ℕ) : ℕ := r + r.choose 2 * q

/-- A rational upper approximation indexed by the desired reciprocal precision. -/
def rationalDensityUpper (k r q : ℕ) : ℚ :=
  finiteSearchDensity (approximationOrder r q) k r

theorem rationalDensityUpper_error {k r q : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hq : 0 < q) (hd : HasDensity k r d) :
    0 ≤ (rationalDensityUpper k r q : ℝ) - d ∧
      (rationalDensityUpper k r q : ℝ) - d < 1 / (q : ℝ) := by
  let n := approximationOrder r q
  have hrn : r ≤ n := by dsimp [n, approximationOrder]; omega
  have hn : 0 < n := by omega
  have hmargin : r.choose 2 * q < n := by dsimp [n, approximationOrder]; omega
  have hreal : (r.choose 2 : ℝ) * (q : ℝ) < (n : ℝ) := by exact_mod_cast hmargin
  have hstrict : (r.choose 2 : ℝ) / (n : ℝ) < 1 / (q : ℝ) := by
    apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hq)).mpr
    simpa only [one_mul] using hreal
  have h := density_error_le hr hrk hrn hd
  change 0 ≤ (finiteSearchDensity n k r : ℝ) - d ∧
    (finiteSearchDensity n k r : ℝ) - d < 1 / (q : ℝ)
  rw [finiteSearchDensity_cast]
  exact ⟨h.1, h.2.trans_lt hstrict⟩

/-- Computable rational lower and upper endpoints, in that order. -/
def rationalDensityInterval (k r q : ℕ) : ℚ × ℚ :=
  let hi := rationalDensityUpper k r q
  (hi - 1 / (q : ℚ), hi)

theorem rationalDensityInterval_spec {k r q : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hq : 0 < q) (hd : HasDensity k r d) :
    ((rationalDensityInterval k r q).1 : ℝ) < d ∧
      d ≤ ((rationalDensityInterval k r q).2 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rationalDensityUpper_error hr hrk hq hd
  dsimp only [rationalDensityInterval]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Choosing `q = 2^bits` gives a computable approximation with absolute
error strictly smaller than one unit in the requested binary precision. -/
theorem rationalDensityUpper_dyadic_error {k r : ℕ} {d : ℝ} (bits : ℕ)
    (hr : 2 ≤ r) (hrk : r ≤ k) (hd : HasDensity k r d) :
    |(rationalDensityUpper k r (2 ^ bits) : ℝ) - d| < 1 / (2 : ℝ) ^ bits := by
  have h := rationalDensityUpper_error hr hrk (q := 2 ^ bits) (by positivity) hd
  rw [abs_of_nonneg h.1]
  simpa using h.2

end FleetHelpers.Erdos712
