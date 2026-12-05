import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Ring.Real
import FleetHelpers.FiniteClique

namespace FleetHelpers

open Filter
open scoped Topology

/-- The complete partite construction bounds the extremal density from below
after clearing both denominators. This form also applies when `m = 0`. -/
theorem factorial_mul_choose_le_pow_mul_cliqueExtremalNumber {r k : ℕ} (m : ℕ)
    (hr : 2 ≤ r) (hk : r < k) :
    r.factorial * (r * m).choose r ≤
      r ^ r * Hypergraph.cliqueExtremalNumber (r * m) r k := by
  calc
    r.factorial * (r * m).choose r = (r * m).descFactorial r :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (r * m) ^ r := Nat.descFactorial_le_pow _ _
    _ = r ^ r * m ^ r := mul_pow _ _ _
    _ ≤ r ^ r * Hypergraph.cliqueExtremalNumber (r * m) r k :=
      Nat.mul_le_mul_left _ (pow_le_cliqueExtremalNumber_mul m hr hk)

/-- Every positive multiple of the uniformity has normalized extremal count
at least `r! / r^r`. -/
theorem partiteDensity_le_normalized_mul {r k m : ℕ}
    (hr : 2 ≤ r) (hk : r < k) (hm : 1 ≤ m) :
    (r.factorial : ℝ) / (r : ℝ) ^ r ≤
      (Hypergraph.cliqueExtremalNumber (r * m) r k : ℝ) / (r * m).choose r := by
  have hrpos : 0 < r := by omega
  have hden : 0 < (r : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hrpos) _
  have hrm : r ≤ r * m := by simpa using Nat.mul_le_mul_left r hm
  have hb : (0 : ℝ) < ((r * m).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrm)
  apply (div_le_div_iff₀ hden hb).mpr
  rw [mul_comm (Hypergraph.cliqueExtremalNumber (r * m) r k : ℝ) _]
  exact_mod_cast factorial_mul_choose_le_pow_mul_cliqueExtremalNumber m hr hk

/-- Every limit of the registered normalized sequence is at least the
density of the balanced complete `r`-partite construction. -/
theorem partiteDensity_le_of_tendsto {r k : ℕ} {d : ℝ} (hr : 2 ≤ r) (hk : r < k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) / (r : ℝ) ^ r ≤ d := by
  have hmul : Tendsto (fun m : ℕ ↦ r * m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, ?_⟩
    intro m hm
    apply hm.trans
    calc
      m = 1 * m := (Nat.one_mul m).symm
      _ ≤ r * m := Nat.mul_le_mul_right m (by omega)
  apply ge_of_tendsto (hd.comp hmul)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  exact partiteDensity_le_normalized_mul hr hk hm

end FleetHelpers
