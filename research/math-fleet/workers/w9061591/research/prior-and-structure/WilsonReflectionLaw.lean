import WilsonLatticeReflection
import WilsonHaar

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped ENNReal BigOperators

def edge {l : ℕ+} (t : Axis) (e : Site l × Axis) : Site l × Axis :=
  (if e.2=t then corner t e.1 else reflected t e.1,e.2)

theorem edge_twice {l : ℕ+} (t : Axis) (e : Site l × Axis) : edge t (edge t e) = e := by
  rcases e with ⟨x,i⟩
  by_cases h : i=t <;> simp [edge,h,corner_twice,reflected_twice]

def edgePerm {l : ℕ+} (t : Axis) : Site l × Axis ≃ Site l × Axis :=
  ⟨edge t,edge t,edge_twice t,edge_twice t⟩

theorem reflection_prior {g : GaugeGroup} {l : ℕ+} (t : Axis) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsInvInvariant haar] :
    MeasurePreserving (reflectConfig (g := g) (l := l) t)
      (Measure.pi (fun _ : Site l × Axis => haar)) (Measure.pi (fun _ : Site l × Axis => haar)) := by
  let μ := fun _ : Site l × Axis => haar
  let E := MeasurableEquiv.arrowCongr' (edgePerm (l := l) t) (MeasurableEquiv.refl g.image)
  have hE : MeasurePreserving E (Measure.pi μ) (Measure.pi μ) :=
    measurePreserving_arrowCongr' μ μ _ _ (fun _ => MeasurePreserving.id _)
  let flip (k : Site l × Axis) (a : g.image) := if k.2=t then a⁻¹ else a
  have hf (k : Site l × Axis) : MeasurePreserving (flip k) haar haar := by
    by_cases h : k.2=t
    · simpa only [flip,if_pos h] using measurePreserving_inv haar
    · simpa only [flip,if_neg h] using MeasurePreserving.id haar
  have mp := (measurePreserving_pi μ μ hf).comp hE
  have eq : ((fun U k => flip k (U k)) ∘ E) = reflectConfig (g := g) (l := l) t := by
    funext U ⟨x,i⟩
    by_cases h : i=t
    · subst i
      change (if t=t then (U (edge t (x,t)))⁻¹ else U (edge t (x,t))) = _
      simp [edge,reflectConfig]
    · change (if i=t then (U (edge t (x,i)))⁻¹ else U (edge t (x,i))) = _
      simp [edge,reflectConfig,h]
  rw [eq] at mp
  exact mp

theorem reflection_law {g : GaugeGroup} {l : ℕ+} (t : Axis) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsInvInvariant haar] :
    MeasurePreserving (reflectConfig (g := g) (l := l) t) (wilsonLaw g l β haar) (wilsonLaw g l β haar) := by
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  have mp := reflection_prior (l := l) t haar
  let T : Configuration g l ≃ᵐ Configuration g l :=
    ⟨⟨reflectConfig t,reflectConfig t,reflectConfig_twice t,reflectConfig_twice t⟩,
      mp.measurable,mp.measurable⟩
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂μ
  let w := fun U : Configuration g l => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)/Z)
  have same (U : Configuration g l) : w (T U) = w U := by
    change ENNReal.ofReal (Real.exp (-β * wilsonEnergy (reflectConfig t U))/Z) = _
    rw [reflection_energy]
  change MeasurePreserving T (μ.withDensity w) (μ.withDensity w)
  refine ⟨T.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (T.measurable hs),withDensity_apply _ hs]
  have mT : MeasurePreserving T μ μ := mp
  simpa only [same] using mT.setLIntegral_comp_preimage_emb T.measurableEmbedding w s

theorem haar_reflection_law {g : GaugeGroup} {l : ℕ+} (t : Axis) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    MeasurePreserving (reflectConfig (g := g) (l := l) t) (wilsonLaw g l β haar) (wilsonLaw g l β haar) := by
  have := WilsonHaar.compact_image g
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  exact reflection_law t β haar

end W9061591.WilsonReflection
end
