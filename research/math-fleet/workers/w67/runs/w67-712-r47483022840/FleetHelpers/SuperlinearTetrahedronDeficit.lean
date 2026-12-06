import FleetHelpers.RamseyTemplatePacking
import FleetHelpers.TetrahedronRamsey
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The gap between the limiting cubic upper envelope and the finite extremal count
eventually exceeds every constant times the vertex order. -/

namespace FleetHelpers.SuperlinearTetrahedronDeficit

open Filter FleetHelpers.Erdos712

def cutoff (s : ℕ) := 1+2*FleetHelpers.TetrahedronRamsey.threshold (8*s)

theorem finite (s : ℕ) (hs : 0 < s) {m : ℕ} (hm : cutoff s ≤ m) (n : ℕ) :
    (6*Hypergraph.cliqueExtremalNumber m 3 4 + 3*s*m)*n.choose 3 ≤
      m^3*Hypergraph.cliqueExtremalNumber n 3 4 := by
  unfold cutoff at hm
  apply FleetHelpers.RamseyTemplatePacking.registered (R := FleetHelpers.TetrahedronRamsey.threshold (8*s))
    hs (by omega) (by omega) ?_ n
  intro H hu hf S size
  exact FleetHelpers.TetrahedronRamsey.independent H hu hf _ S size

theorem envelope (s : ℕ) (hs : 0 < s) {m : ℕ} (hm : cutoff s ≤ m) {d : ℝ}
    (hd : HasDensity 4 3 d) :
    6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*(s : ℝ)*m ≤ d*(m : ℝ)^3 := by
  have pos : (0 : ℝ) < m := by
    apply Nat.cast_pos.mpr
    unfold cutoff at hm
    omega
  apply (div_le_iff₀ (pow_pos pos 3)).mp
  apply le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have h : (6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ) + 3*(s : ℝ)*m)*(n.choose 3 : ℝ) ≤
      (m : ℝ)^3 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by exact_mod_cast finite s hs hm n
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos pos 3)).mpr (by simpa only [mul_comm (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ)] using h)

/-- For the actual tetrahedron density d, (d m³ − 6 ex(m))/m tends to positive infinity. -/
theorem superlinear {d : ℝ} (hd : HasDensity 4 3 d) :
    Tendsto (fun m : ℕ => (d*(m : ℝ)^3 - 6*(Hypergraph.cliqueExtremalNumber m 3 4 : ℝ))/(m : ℝ))
      atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨s,hs⟩ := exists_nat_gt (max b 1)
  have sr : (1 : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) hs
  have br : b < (s : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs
  have sp : 0 < s := Nat.cast_pos.mp (show (0 : ℝ) < s by linarith only [sr])
  filter_upwards [eventually_ge_atTop (cutoff s)] with m hm
  have mr : (0 : ℝ) < m := by
    apply Nat.cast_pos.mpr
    unfold cutoff at hm
    omega
  apply (le_div_iff₀ mr).mpr
  have bs : b ≤ 3*(s : ℝ) := by linarith only [br,sr]
  have scaled := mul_le_mul_of_nonneg_right bs mr.le
  linarith only [scaled,envelope s sp hm hd]

end FleetHelpers.SuperlinearTetrahedronDeficit
