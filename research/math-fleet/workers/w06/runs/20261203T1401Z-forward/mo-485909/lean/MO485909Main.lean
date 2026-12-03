import MO485909Convergence
import MO485909NonAU
import MO485909Model

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

/-- A complete counterexample, together with its actual von Neumann model
and faithful normal semifinite trace certificate. -/
theorem certified_counterexample : ModelCertificate ∧
    ∃ x : ℕ → Algebra,
      (∀ n, energy (x n) < ⊤) ∧
      Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
      BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x := by
  exact ⟨modelCertificate, sequence, sequence_energy_finite, sequence_l2Norm_tendsto,
    sequence_bilaterallyAlmostUniformlyZero, sequence_not_almostUniformlyZero⟩

theorem full_counterexample :
    ∃ x : ℕ → Algebra,
      (∀ n, energy (x n) < ⊤) ∧
      Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
      BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x :=
  certified_counterexample.2

#print axioms certified_counterexample
#print axioms full_counterexample

end OMA.S_mo_485909
