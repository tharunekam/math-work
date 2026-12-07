import WilsonPlaquetteMarginal
import WilsonUVStatistics
import Mathlib.MeasureTheory.Integral.Prod

namespace W9061591.WilsonZeroCoupling
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonLocalEnergy WilsonUV MeasureTheory

theorem zero_law {g : GaugeGroup} (l : ℕ+) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    wilsonLaw g l 0 haar = Measure.pi (fun _ : Site l × Axis => haar) := by
  simp [wilsonLaw]

private theorem mp_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {t : X → Y} (hm : MeasurePreserving t μ ν)
    (f : Y → ℝ) (hf : AEStronglyMeasurable f ν) : (∫ u, f (t u) ∂μ) = ∫ v, f v ∂ν := by
  rw [← integral_map hm.aemeasurable (hm.map_eq ▸ hf),hm.map_eq]

theorem link_factorization {g : GaugeGroup} (l : ℕ+) (large : 1 < l.val) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (x : Site l) (i j : Axis) (ij : i ≠ j)
    (f : g.image → ℝ) (fc : Continuous f) (b : Configuration g l → ℝ) (bc : Continuous b)
    (invariant : ∀ h U, b (translate (x,i) h U) = b U) :
    (∫ U, f (plaquette U x i j)*b U ∂wilsonLaw g l 0 haar) =
      (∫ h, f h ∂haar) * ∫ U, b U ∂wilsonLaw g l 0 haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  rw [zero_law]
  let μ := Measure.pi (fun _ : Site l × Axis => haar)
  let p := fun U : Configuration g l => plaquette U x i j
  have pc : Continuous p := by dsimp [p,plaquette]; fun_prop
  let F := fun (h : g.image) (U : Configuration g l) => f (h*p U)*b U
  have joint : Continuous (Function.uncurry F) :=
    (fc.comp (continuous_fst.mul (pc.comp continuous_snd))).mul (bc.comp continuous_snd)
  have hi : Integrable (Function.uncurry F) (haar.prod μ) :=
    joint.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have each (h : g.image) : (∫ U, F h U ∂μ) = ∫ U, f (p U)*b U ∂μ := by
    have t := mp_integral (prior_translate (l := l) haar (x,i) h)
      (fun U => f (p U)*b U) ((fc.comp pc).mul bc).aestronglyMeasurable
    simpa only [F,p,plaquette_translate large x i j ij,invariant] using t
  have right (U : Configuration g l) : (∫ h, F h U ∂haar) = (∫ h, f h ∂haar)*b U := by
    dsimp only [F]
    rw [integral_mul_const]
    rw [mp_integral (WilsonGauge.probability_mul_right haar (p U)) f fc.aestronglyMeasurable]
  calc
    _ = ∫ h, ∫ U, F h U ∂μ ∂haar := by simp only [each,integral_const,measureReal_univ,one_smul]
    _ = ∫ U, ∫ h, F h U ∂haar ∂μ := integral_integral_swap hi
    _ = _ := by simp_rw [right]; rw [integral_const_mul]

theorem unchanged_plaquette {g : GaugeGroup} {l : ℕ+} (e : Site l × Axis)
    (y : Site l) (k m : Axis) (h1 : (y,k) ≠ e) (h2 : (y+Pi.single k 1,m) ≠ e)
    (h3 : (y+Pi.single m 1,k) ≠ e) (h4 : (y,m) ≠ e) (h : g.image) (U : Configuration g l) :
    plaquette (translate e h U) y k m = plaquette U y k m := by
  simp only [plaquette,translate,if_neg h1,if_neg h2,if_neg h3,if_neg h4,one_mul]

end W9061591.WilsonZeroCoupling
