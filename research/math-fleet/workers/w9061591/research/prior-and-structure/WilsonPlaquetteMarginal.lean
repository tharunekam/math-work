import WilsonEquivariantLaw

/-!
# A Wilson plaquette marginal compares to Haar, uniformly in the lattice size

A left translation on the first link translates the plaquette by the same
group element, while moving the finite Wilson density by a bounded factor.
Averaging the translated marginal over Haar then gives both inequalities.
-/

namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped ENNReal

theorem plaquette_translate {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (x : Site l) (i j : Axis) (distinct : i ≠ j) (h : g.image) (U : Configuration g l) :
    plaquette (translate (x,i) h U) x i j = h * plaquette U x i j := by
  have nonzero : (Pi.single j 1 : Site l) ≠ 0 := by
    intro he
    have hj := congrArg (fun y : Site l => y j) he
    have zero : (1 : ZMod l.val) = 0 := by simpa using hj
    exact (ne_of_gt large) (ZMod.one_eq_zero_iff.mp zero)
  have translated : x + Pi.single j 1 ≠ x := by
    intro he
    exact nonzero (add_left_cancel (a := x) (show x+Pi.single j 1=x+0 by simpa only [add_zero] using he))
  have h2 : (x+Pi.single i 1,j) ≠ (x,i) := fun e => distinct (congrArg Prod.snd e).symm
  have h3 : (x+Pi.single j 1,i) ≠ (x,i) := fun e => translated (congrArg Prod.fst e)
  have h4 : (x,j) ≠ (x,i) := fun e => distinct (congrArg Prod.snd e).symm
  simp only [plaquette,translate,if_neg h2,if_neg h3,if_neg h4,one_mul,mul_assoc]
  simp

/-- Both inequalities also cover zero and infinite test integrals. -/
theorem plaquette_marginal_bounds {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x : Site l) (i j : Axis) (distinct : i ≠ j) (f : g.image → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ h, f h ∂haar) ≤ ENNReal.ofReal (Real.exp (12*|β|)) *
      (∫⁻ U, f (plaquette U x i j) ∂wilsonLaw g l β haar) ∧
    (∫⁻ U, f (plaquette U x i j) ∂wilsonLaw g l β haar) ≤
      ENNReal.ofReal (Real.exp (12*|β|)) * (∫⁻ h, f h ∂haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  refine equivariant_marginal_bounds β haar (x,i) (fun U => plaquette U x i j) ?_
    (plaquette_translate large x i j distinct) f hf
  apply Continuous.measurable
  dsimp only [plaquette]
  fun_prop

end W9061591.WilsonLocalEnergy
