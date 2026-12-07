import WilsonPairHaarLaw
import WilsonPlaquetteMarginal

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped ENNReal

theorem plaquette_unaffected {g : GaugeGroup} {l : ℕ+} (x y : Site l) (i j k : Axis)
    (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k) (a : g.image) (U : Configuration g l) :
    plaquette (translate (x,i) a U) y i j = plaquette U y i j := by
  have e₁ : (y,i) ≠ (x,i) := fun e => away (congrArg (fun z : Site l × Axis => z.1 k) e)
  have e₂ : (y+Pi.single i 1,j) ≠ (x,i) := fun e => distinct (congrArg Prod.snd e).symm
  have e₃ : (y+Pi.single j 1,i) ≠ (x,i) := by
    intro e
    have h := congrArg (fun z : Site l × Axis => z.1 k) e
    exact away (by simpa [Pi.add_apply, Pi.single_eq_of_ne other] using h)
  have e₄ : (y,j) ≠ (x,i) := fun e => distinct (congrArg Prod.snd e).symm
  simp only [plaquette,translate,if_neg e₁,if_neg e₂,if_neg e₃,if_neg e₄,one_mul]

theorem separated_plaquette_pair_bounds {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k)
    (F : g.image × g.image → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ b, ∫⁻ a, F (a,b) ∂haar ∂haar) ≤ (ENNReal.ofReal (Real.exp (12*|β|)))^2 *
      (∫⁻ U, F (plaquette U x i j,plaquette U y i j) ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, F (plaquette U x i j,plaquette U y i j) ∂wilsonLaw g l β haar) ≤
      (ENNReal.ofReal (Real.exp (12*|β|)))^2 * (∫⁻ b, ∫⁻ a, F (a,b) ∂haar ∂haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have obs (z : Site l) : Measurable (fun U : Configuration g l => plaquette U z i j) := by
    apply Continuous.measurable
    dsimp only [plaquette]
    fun_prop
  exact pair_marginal_bounds β haar (x,i) (y,i) _ _ (obs x) (obs y)
    (plaquette_translate large x i j distinct) (plaquette_unaffected x y i j k distinct other away)
    (plaquette_translate large y i j distinct) F hF

/-- The two actual Wilson insertions have product Haar law at zero coupling. -/
theorem separated_plaquette_pair_zero {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k)
    (F : g.image × g.image → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ U, F (plaquette U x i j,plaquette U y i j) ∂wilsonLaw g l 0 haar) =
      ∫⁻ b, ∫⁻ a, F (a,b) ∂haar ∂haar := by
  have h := separated_plaquette_pair_bounds large 0 haar x y i j k distinct other away F hF
  simp only [abs_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_pow,one_mul] at h
  exact le_antisymm h.2 h.1

end W9061591.WilsonLocalEnergy
end
