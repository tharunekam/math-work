import WilsonTwoPlaquetteMarginal
import Mathlib.Probability.Moments.Covariance

noncomputable section
namespace W9061591.WilsonLocalEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem independent_of_product_tests {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) [IsFiniteMeasure μ] (H : Measure G) [IsProbabilityMeasure H]
    (p q : X → G) (hp : Measurable p) (hq : Measurable q)
    (tests : ∀ (F : G × G → ℝ≥0∞), Measurable F →
      (∫⁻ u, F (p u,q u) ∂μ) = ∫⁻ b, ∫⁻ a, F (a,b) ∂H ∂H) :
    MeasurePreserving (fun u => (p u,q u)) μ (H.prod H) ∧ IndepFun p q μ := by
  let z := fun u => (p u,q u)
  have mz : Measurable z := hp.prodMk hq
  have push : MeasurePreserving z μ (H.prod H) := by
    refine ⟨mz,Measure.ext fun s hs => ?_⟩
    let F := s.indicator (fun _ : G × G => (1 : ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator hs
    have value (ν : Measure (G × G)) : (∫⁻ y, F y ∂ν) = ν s := by
      change (∫⁻ y, s.indicator (fun _ : G × G => (1:ℝ≥0∞)) y ∂ν) = ν s
      rw [lintegral_indicator hs]
      simp
    calc
      (Measure.map z μ) s = ∫⁻ y, F y ∂Measure.map z μ := (value _).symm
      _ = ∫⁻ u, F (p u,q u) ∂μ := lintegral_map hF mz
      _ = ∫⁻ b, ∫⁻ a, F (a,b) ∂H ∂H := tests F hF
      _ = ∫⁻ y, F y ∂H.prod H := (lintegral_prod_symm F hF.aemeasurable).symm
      _ = _ := value _
  have first : Measure.map p μ = H := (measurePreserving_fst.comp push).map_eq
  have second : Measure.map q μ = H := (measurePreserving_snd.comp push).map_eq
  refine ⟨push,(indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hq.aemeasurable).2 ?_⟩
  rw [first,second]
  exact push.map_eq

theorem separated_plaquettes_independent {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k) :
    MeasurePreserving (fun U => (plaquette U x i j,plaquette U y i j))
      (wilsonLaw g l 0 haar) (haar.prod haar) ∧
      IndepFun (fun U => plaquette U x i j) (fun U => plaquette U y i j) (wilsonLaw g l 0 haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsProbabilityMeasure (wilsonLaw g l 0 haar) := WilsonNormalization.law_probability 0 haar
  have obs (z : Site l) : Measurable (fun U : Configuration g l => plaquette U z i j) := by
    apply Continuous.measurable
    dsimp only [plaquette]
    fun_prop
  exact independent_of_product_tests (wilsonLaw g l 0 haar) haar _ _ (obs x) (obs y)
    (separated_plaquette_pair_zero large haar x y i j k distinct other away)

theorem separated_plaquette_covariance_zero {g : GaugeGroup} {l : ℕ+} (large : 1 < l.val)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsMulLeftInvariant haar]
    (x y : Site l) (i j k : Axis) (distinct : i ≠ j) (other : k ≠ j) (away : y k ≠ x k)
    (A B : g.image → ℝ) (hA : Measurable A) (hB : Measurable B)
    (a₂ : MemLp (fun U => A (plaquette U x i j)) 2 (wilsonLaw g l 0 haar))
    (b₂ : MemLp (fun U => B (plaquette U y i j)) 2 (wilsonLaw g l 0 haar)) :
    covariance (fun U => A (plaquette U x i j)) (fun U => B (plaquette U y i j)) (wilsonLaw g l 0 haar) = 0 :=
  ((separated_plaquettes_independent large haar x y i j k distinct other away).2.comp hA hB).covariance_eq_zero a₂ b₂

end W9061591.WilsonLocalEnergy
end
