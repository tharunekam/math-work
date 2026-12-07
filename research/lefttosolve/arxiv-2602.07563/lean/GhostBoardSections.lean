import GhostTiltMoment
import GhostDisintegration

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostBoardSections

open WastlundExponentialBoard WastlundGhostBoardMoments WastlundGhostVolume

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ

theorem measurableTotal (m n : ℕ) : Measurable (@boardTotal m n) := by
  unfold boardTotal
  fun_prop

theorem ae_nonnegative (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ i j, 0 ≤ a i j := by
  let S : Set (Board m n) := {a | ∀ i j, 0 ≤ a i j}
  have hs : MeasurableSet S := by
    dsimp [S]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [boardDensity]
  have hf : Measurable (fun a : Board m n =>
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by fun_prop
  rw [ae_withDensity_iff hf]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Board m n))) hs] with a ha
  exact fun _ => ha

theorem ae_total_nonnegative (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, 0 ≤ boardTotal a :=
  (ae_nonnegative m n).mono fun a ha =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem measurableCubeSet {B : Ω → ℝ} (hB : Measurable B) :
    MeasurableSet {p : Ω × (ι → ℝ) | p.2 ∈ cube ι (B p.1)} := by
  have hv (i : ι) : Measurable (fun p : Ω × (ι → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  change MeasurableSet {p : Ω × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∀ i, p.2 i ≤ B p.1}
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hv i)).inter
    (MeasurableSet.iInter fun i => measurableSet_le (hv i) (hB.comp measurable_fst))

theorem measurableCubeIntegral {B : Ω → ℝ} (hB : Measurable B)
    (F : Ω × (ι → ℝ) → ℂ) (hF : Measurable F) :
    Measurable (fun a => ∫ v in cube ι (B a), F (a,v)) := by
  classical
  let E := {p : Ω × (ι → ℝ) | p.2 ∈ cube ι (B p.1)}
  have hi : Measurable (fun a : Ω => ∫ v : ι → ℝ, E.indicator F (a,v)) :=
    (hF.indicator (measurableCubeSet hB)).stronglyMeasurable.integral_prod_right'.measurable
  have he (a : Ω) : (fun v : ι → ℝ => E.indicator F (a,v)) =
      (cube ι (B a)).indicator (fun v => F (a,v)) := by
    funext v
    by_cases h : v ∈ cube ι (B a)
    · have hg : (a,v) ∈ E := h
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem h]
    · have hg : (a,v) ∉ E := h
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem h]
  simpa only [he, integral_indicator measurableSet_Icc] using hi

theorem cubeNorm {B D : ℝ} (hB : 0 ≤ B) (F : (ι → ℝ) → ℂ)
    (hb : ∀ v ∈ cube ι B, ‖F v‖ ≤ D) :
    ‖∫ v in cube ι B, F v‖ ≤ D * B ^ Fintype.card ι := by
  have hv : (volume : Measure (ι → ℝ)).real (cube ι B) = B ^ Fintype.card ι := by
    change (volume (Icc (fun _ : ι => (0 : ℝ)) (fun _ => B))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hB)]
    simp
  rw [← hv]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb

end WastlundGhostBoardSections
