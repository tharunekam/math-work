import Mathlib
import FleetHelpers.BlowupCount

namespace FleetHelpers

open Filter
open scoped Topology

/-- Blowing up the complete `r`-uniform family on `a < k` vertices gives
the balanced complete `a`-partite family on `a * m` vertices. -/
theorem choose_mul_pow_le_cliqueExtremalNumber {a r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hrk : r ≤ k) (ha : a < k) :
    a.choose r * m ^ r ≤ Hypergraph.cliqueExtremalNumber (a * m) r k := by
  classical
  let H := (Finset.univ : Finset (Fin a)).powersetCard r
  have huniform : H.IsUniform r := by
    intro e he
    exact (Finset.mem_powersetCard.mp he).2
  have hfree : ¬ H.ContainsCompleteHypergraph r k := by
    rintro ⟨S, hS, _⟩
    have hle : S.card ≤ a := by simpa using S.card_le_univ
    omega
  simpa [H] using Blowup.balanced_count_le_extremal H huniform hfree hr hrk m

/-- The corresponding density inequality with denominators cleared. -/
theorem factorial_mul_choose_mul_choose_le_extremal {a r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hrk : r ≤ k) (ha : a < k) :
    (r.factorial * a.choose r) * (a * m).choose r ≤
      a ^ r * Hypergraph.cliqueExtremalNumber (a * m) r k := by
  calc
    (r.factorial * a.choose r) * (a * m).choose r =
        a.choose r * (r.factorial * (a * m).choose r) := by ac_rfl
    _ = a.choose r * (a * m).descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ a.choose r * (a * m) ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = a ^ r * (a.choose r * m ^ r) := by rw [mul_pow]; ac_rfl
    _ ≤ a ^ r * Hypergraph.cliqueExtremalNumber (a * m) r k :=
      Nat.mul_le_mul_left _ (choose_mul_pow_le_cliqueExtremalNumber m hr hrk ha)

/-- Any limit of the registered normalized extremal counts is bounded below
by the limiting density of the balanced `a`-partite construction. -/
theorem multicolourDensity_le_of_tendsto {a r k : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hra : r ≤ a) (ha : a < k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * a.choose r / (a : ℝ) ^ r ≤ d := by
  have hmul : Tendsto (fun m : ℕ ↦ a * m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, ?_⟩
    intro m hm
    apply hm.trans
    calc
      m = 1 * m := (Nat.one_mul m).symm
      _ ≤ a * m := Nat.mul_le_mul_right m (by omega)
  apply ge_of_tendsto (hd.comp hmul)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hpow : 0 < (a : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr (show 0 < a by omega)) _
  have ham : a ≤ a * m := by simpa using Nat.mul_le_mul_left a hm
  have hbin : (0 : ℝ) < ((a * m).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hra.trans ham))
  change (r.factorial : ℝ) * a.choose r / (a : ℝ) ^ r ≤
    (Hypergraph.cliqueExtremalNumber (a * m) r k : ℝ) / (a * m).choose r
  apply (div_le_div_iff₀ hpow hbin).mpr
  rw [mul_comm (Hypergraph.cliqueExtremalNumber (a * m) r k : ℝ) _]
  exact_mod_cast factorial_mul_choose_mul_choose_le_extremal m hr (hra.trans ha.le) ha

/-- Taking `k - 1` vertex classes gives the multipartite Turán lower bound. -/
theorem turanPartiteDensity_le_of_tendsto {r k : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hk : r < k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * (k - 1).choose r / ((k - 1 : ℕ) : ℝ) ^ r ≤ d := by
  exact multicolourDensity_le_of_tendsto (a := k - 1) hr (by omega) (by omega) hd

end FleetHelpers
