import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

abbrev Block (j : ℕ) := Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℂ
noncomputable abbrev Algebra := lp Block ∞

noncomputable def trace (a : Algebra) : ℝ≥0∞ :=
  ∑' j : ℕ, (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace (a j)).re

noncomputable def energy (a : Algebra) : ℝ≥0∞ := trace (star a * a)

/-- The noncommutative L2 norm on the trace-finite bounded elements. -/
noncomputable def l2Norm (a : Algebra) : ℝ := Real.sqrt (energy a).toReal

def BilaterallyAlmostUniformlyZero (x : ℕ → Algebra) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Algebra, IsStarProjection e ∧
    trace (1 - e) < ENNReal.ofReal ε ∧
    Tendsto (fun n => ‖e * x n * e‖) atTop (𝓝 0)

def AlmostUniformlyZero (x : ℕ → Algebra) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Algebra, IsStarProjection e ∧
    trace (1 - e) < ENNReal.ofReal ε ∧
    Tendsto (fun n => ‖x n * e‖) atTop (𝓝 0)

noncomputable def row (j : ℕ) (k : Fin (2 ^ j)) : Algebra :=
  lp.single ∞ j (Matrix.single 0 k (1 : ℂ))

noncomputable def sequence (n : ℕ) : Algebra :=
  let p := Nat.unpair n
  if h : p.2 < 2 ^ p.1 then row p.1 ⟨p.2, h⟩ else 0

end OMA.S_mo_485909
