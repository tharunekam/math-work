import ExponentialBoard
import ExponentialRace
import GhostVolume

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostDisintegration

open WastlundGhostVolume

abbrev law (ι : Type*) [Fintype ι] (h : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => expMeasure h

/-- On a bounded nonnegative interval, the cheap one-clock restriction has
its actual exponential density, with no nonnegativity indicator left. -/
theorem axisDensity (h B : ℝ) :
    (expMeasure h).restrict (Icc 0 B) =
      (volume.restrict (Icc 0 B)).withDensity
        (fun x : ℝ => ENNReal.ofReal (h * Real.exp (-(h*x)))) := by
  change (volume.withDensity (exponentialPDF h)).restrict _ = _
  rw [restrict_withDensity measurableSet_Icc]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact exponentialPDF_of_nonneg hx.1

theorem cubeDensity {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) (B : ℝ) :
    (law ι h).restrict (cube ι B) =
      ((volume : Measure (ι → ℝ)).restrict (cube ι B)).withDensity
        (fun x : ι → ℝ => ENNReal.ofReal
          (h^(Fintype.card ι) * Real.exp (-(h * (∑ i, x i))))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let f : ℝ → ℝ := fun x => h * Real.exp (-(h*x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hi : Integrable f (volume.restrict (Icc 0 B)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc hc.continuousOn
  have hn : ∀ x, 0 ≤ f x := fun x => mul_nonneg hh.le (Real.exp_nonneg _)
  have hp := WastlundExponentialBoard.productDensity (ι := ι)
    (volume.restrict (Icc 0 B)) ((expMeasure h).restrict (Icc 0 B)) f hi hn (axisDensity h B)
  have he : cube ι B = univ.pi (fun _ : ι => Icc (0:ℝ) B) := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ B) ↔ _
    simp only [mem_pi, mem_univ, forall_true_left, mem_Icc]
    exact ⟨fun a i => ⟨a.1 i, a.2 i⟩, fun a => ⟨fun i => (a i).1, fun i => (a i).2⟩⟩
  rw [he]
  change (Measure.pi (fun _ : ι => expMeasure h)).restrict _ =
    ((Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi, hp]
  congr 1
  funext x
  unfold f
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem cubeIntegral {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) (B : ℝ)
    (Y : (ι → ℝ) → ℂ) :
    (∫ x in cube ι B, Y x ∂law ι h) =
      h^Fintype.card ι • ∫ x in cube ι B, Real.exp (-(h * (∑ i, x i))) • Y x := by
  rw [cubeDensity hh]
  have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal
      (h^Fintype.card ι * Real.exp (-(h * (∑ i, x i))))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (ENNReal.ofReal (h^Fintype.card ι * Real.exp (-(h * ∑ i, x i)))).toReal • Y x =
    h^Fintype.card ι • (Real.exp (-(h * ∑ i, x i)) • Y x)
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hh.le _) (Real.exp_nonneg _)), smul_smul]

/-- Coordinate split: cheap clocks fill the cube, clocks in the complement
all survived B. The statistic only reads the cheap coordinates on this event. -/
theorem splitStratum {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (p : ι → Prop) [DecidablePred p] (Y : (Subtype p → ℝ) → ℂ) :
    (∫ x in (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p) ⁻¹'
        (cube (Subtype p) B ×ˢ {v : {i // ¬p i} → ℝ | ∀ i, B < v i}),
      Y (fun i => x i) ∂law ι h) =
    h^(Fintype.card (Subtype p)) •
      ∫ x in cube (Subtype p) B, weight h B (Fintype.card {i // ¬p i}) x • Y x := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let T := {v : {i // ¬p i} → ℝ | ∀ i, B < v i}
  let m₁ := law (Subtype p) h
  let m₂ := law {i // ¬p i} h
  let C := cube (Subtype p) B
  let t : ℝ := Real.exp (-(((Fintype.card {i // ¬p i} : ℕ) : ℝ)*h*B))
  have hm : MeasurePreserving e (law ι h) (m₁.prod m₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => expMeasure h) p
  have ht : (m₂.restrict T).real univ = t := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    have hs := WastlundExponentialRace.survive (fun _ : {i // ¬p i} => h) (fun _ => hh) hB
    change ((law {i // ¬p i} h) T).toReal = _
    change (law {i // ¬p i} h) T = _ at hs
    rw [hs, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    simp [t]
  calc
    _ = ∫ q in C ×ˢ T, Y q.1 ∂m₁.prod m₂ :=
      hm.setIntegral_preimage_emb e.measurableEmbedding (fun q => Y q.1) _
    _ = t • ∫ x in C, Y x ∂m₁ := by
      rw [← Measure.prod_restrict, integral_fun_fst, ht]
    _ = _ := by
      change t • (∫ x in cube (Subtype p) B, Y x ∂law (Subtype p) h) = _
      rw [cubeIntegral hh, ← integral_smul, ← integral_smul, ← integral_smul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [smul_smul]
      congr 1
      unfold weight t
      rw [show -(h * ((∑ i, x i) + (Fintype.card {i // ¬p i} : ℝ) * B)) =
        -((Fintype.card {i // ¬p i} : ℝ) * h * B) + -(h * ∑ i, x i) by ring,
        Real.exp_add]
      ring

end WastlundGhostDisintegration
