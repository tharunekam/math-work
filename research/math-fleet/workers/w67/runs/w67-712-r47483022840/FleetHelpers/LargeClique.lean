import Mathlib.Order.Filter.AtTopBot.Archimedean
import FleetHelpers.DensityError

open Filter
open scoped Topology

namespace FleetHelpers.Erdos712

/-- On m vertices a forbidden (m+1)-clique excludes no edges. The finite-size
estimate at that order gives a quantitative bound as the forbidden order varies. -/
theorem density_near_one_of_large_clique {m r : ℕ} {d : ℝ} (hr : 2 ≤ r) (hrm : r ≤ m)
    (hd : HasDensity (m+1) r d) :
    1 - (r.choose 2 : ℝ) / (m : ℝ) ≤ d ∧ d ≤ 1 := by
  have h := density_error_le hr (by omega) hrm hd
  have hc : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hfull : edgeDensity m (m+1) r = 1 := by
    change (Hypergraph.cliqueExtremalNumber m r (m+1) : ℝ) / (m.choose r : ℝ) = 1
    rw [FleetHelpers.cliqueExtremalNumber_of_lt (Nat.lt_succ_self m), div_self hc.ne']
  rw [hfull] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- With fixed uniformity, every choice of the limiting densities tends to one
as the size of the forbidden clique tends to infinity. -/
theorem density_tends_to_one_in_clique_order {r : ℕ} (hr : 2 ≤ r) (d : ℕ → ℝ)
    (hd : ∀ k, r < k → HasDensity k r (d k)) : Tendsto d atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hl : Tendsto (fun m : ℕ => 1 - (r.choose 2 : ℝ)/(m : ℝ)) atTop (𝓝 1) := by
    have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ (r.choose 2 : ℝ)) atTop (𝓝 (r.choose 2 : ℝ)) :=
      tendsto_const_nhds
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
        (hconst.mul hrec)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop r] with m hm
    exact (density_near_one_of_large_clique hr hm (hd (m+1) (by omega))).1
  · filter_upwards [eventually_ge_atTop r] with m hm
    exact (density_near_one_of_large_clique hr hm (hd (m+1) (by omega))).2

end FleetHelpers.Erdos712
