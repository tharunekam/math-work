import CubicInverseCore

namespace E138Regularity.Higher

open scoped BigOperators

/-- Integrate successive independent physical samples translated by the same
center. The conditional probe density factors before the choice of center. -/
noncomputable def translated_probe_moment {G : Type*} [AddCommGroup G] [Fintype G]
    (w : G → ℝ) (z : G) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 𝔼 u : G, w (z + u) * translated_probe_moment w z n

theorem translated_probe_moment_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (w : G → ℝ) (z : G) (n : ℕ) :
    translated_probe_moment w z n = (𝔼 u : G, w u) ^ n := by
  induction n with
  | zero => simp [translated_probe_moment]
  | succ n ih =>
      have shift : (𝔼 u : G, w (z + u)) = 𝔼 u : G, w u :=
        Fintype.expect_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)
      simp only [translated_probe_moment, ih]
      calc
        _ = (𝔼 u : G, w (z + u)) * (𝔼 u : G, w u) ^ n := by rw [Finset.expect_mul]
        _ = _ := by rw [shift, pow_succ]; ring

/-- If the good empirical translations cover seven eighths of the raw probe
mass, every sufficiently large good Fourier character is already detected
by the unfiltered physical product. -/
theorem probe_large_spectrum_transfer {raw good : ℂ} {mass retained : ℝ}
    (mass_nonneg : 0 ≤ mass) (coverage : 7 * mass / 8 ≤ retained)
    (good_frequency : retained / 2 ≤ ‖good‖) (loss : ‖good - raw‖ ≤ mass - retained) :
    mass / 4 ≤ ‖raw‖ := by
  have bound := norm_add_le (good - raw) raw
  rw [sub_add_cancel] at bound
  linarith

/-- The physical product remains a large raw test even when the exact
Freiman core discards a small amount at each sampled site. -/
theorem small_core_loss_on_repeated_probes {a b : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1 : ℕ) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have nonneg : 0 ≤ a - b := sub_nonneg.mpr hle
      have tail := mul_le_mul_of_nonneg_right ih ha
      have bp : b ^ (n + 1) ≤ a ^ (n + 1) :=
        pow_le_pow_left₀ hb hle (n + 1)
      have last := mul_le_mul_of_nonneg_right bp nonneg
      calc
        a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
          (a ^ (n + 1) - b ^ (n + 1)) * a + b ^ (n + 1) * (a - b) := by ring
        _ ≤ ((n + 1 : ℕ) * (a - b) * a ^ n) * a + a ^ (n + 1) * (a - b) :=
          add_le_add tail last
        _ = _ := by push_cast; ring

end E138Regularity.Higher
