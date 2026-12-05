import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Ring.Real

open Filter
open scoped Topology

namespace FleetHelpers.Erdos712

noncomputable abbrev edgeDensity (n k r : ℕ) : ℝ :=
  (Hypergraph.cliqueExtremalNumber n r k : ℝ) / (n.choose r : ℝ)

abbrev HasDensity (k r : ℕ) (value : ℝ) : Prop :=
  Tendsto (fun n : ℕ => edgeDensity n k r) atTop (𝓝 value)

abbrev AnswersProblem (value : ℕ → ℕ → ℝ) : Prop :=
  ∀ k r : ℕ, 2 < r → r < k → HasDensity k r (value k r)

theorem density_unique {k r : ℕ} {a b : ℝ}
    (ha : HasDensity k r a) (hb : HasDensity k r b) : a = b :=
  tendsto_nhds_unique ha hb

theorem tetrahedron_of_answer {value : ℕ → ℕ → ℝ} (h : AnswersProblem value) :
    HasDensity 4 3 (value 4 3) :=
  h 4 3 (by decide) (by decide)

/-- An eventual upper bound on edge counts bounds every limiting density. -/
theorem density_le_of_finite_counts {k r : ℕ} {d b : ℝ} (hd : HasDensity k r d)
    (hb : ∀ᶠ n : ℕ in atTop,
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) ≤ b * (n.choose r : ℝ)) :
    d ≤ b := by
  apply le_of_tendsto hd
  filter_upwards [hb, eventually_ge_atTop r] with n hn hr
  have hp : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  exact (div_le_iff₀ hp).2 hn

/-- A construction supplying a matching lower bound bounds the same limit from below. -/
theorem le_density_of_finite_counts {k r : ℕ} {d b : ℝ} (hd : HasDensity k r d)
    (hb : ∀ᶠ n : ℕ in atTop,
      b * (n.choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber n r k : ℝ)) :
    b ≤ d := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd
  filter_upwards [hb, eventually_ge_atTop r] with n hn hr
  have hp : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  exact (le_div_iff₀ hp).2 hn

end FleetHelpers.Erdos712
