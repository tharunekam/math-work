import WilsonReplicaPrior
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter

def HalfObservable {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis) (F : Configuration g l → ℂ) : Prop :=
  ∀ U V, (∀ k : Bond l, edgeSide h t k.1 k.2 ≠ .negative → U k = V k) → F U = F V

private theorem reflect_congr {g : GaugeGroup} {l : ℕ+} (t : Axis) (U V : Configuration g l)
    (k : Bond l) (eq : U (edge t k) = V (edge t k)) : reflectConfig t U k = reflectConfig t V k := by
  rcases k with ⟨x,i⟩
  by_cases same : i=t
  · subst i
    simpa [reflectConfig] using congrArg Inv.inv (show U (corner t x,t) = V (corner t x,t) by simpa [edge] using eq)
  · simpa [reflectConfig,same] using (show U (reflected t x,i) = V (reflected t x,i) by simpa [edge,same] using eq)

theorem observable_replicas {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h) (even : l.val=2*h)
    (t : Axis) {F : Configuration g l → ℂ} (half : HalfObservable h t F)
    (q : Configuration g l × Configuration g l × Configuration g l) :
    F (replicas h t q) = F (prepare h t q.1 q.2.1) ∧
    F (reflectConfig t (replicas h t q)) = F (prepare h t q.1 q.2.2) := by
  constructor
  · apply half
    intro k ne
    exact if_neg ne
  · apply half
    intro k ne
    rcases k with ⟨x,i⟩
    cases cl : edgeSide h t x i with
    | negative => exact (ne cl).elim
    | fixed =>
      rw [boundary_link_fixed pos even t _ x i cl]
      simp [replicas,glue,prepare,cl]
    | positive =>
      let V := prepare h t q.1 q.2.2
      have neg := reflected_edge_side pos even t x i
      rw [cl] at neg
      have eq : replicas h t q (edge t (x,i)) = reflectConfig t V (edge t (x,i)) := if_pos neg
      exact (reflect_congr t _ _ (x,i) eq).trans (congrFun (reflectConfig_twice t V) (x,i))

def halfAmplitude {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis) (β : ℝ)
    (F : Configuration g l → ℂ) (B U : Configuration g l) : ℂ :=
  (Real.exp (-(β/2)*halfEnergy h t (prepare h t B U)) : ℝ) * F (prepare h t B U)

def observableWeight {g : GaugeGroup} {l : ℕ+} (t : Axis) (β : ℝ)
    (F : Configuration g l → ℂ) (U : Configuration g l) : ℂ :=
  (Real.exp (-β*wilsonEnergy U) : ℝ) * (star (F (reflectConfig t U)) * F U)

theorem split_observable_weight {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h) (even : l.val=2*h)
    (t : Axis) (β : ℝ) {F : Configuration g l → ℂ} (half : HalfObservable h t F)
    (q : Configuration g l × Configuration g l × Configuration g l) :
    observableWeight t β F (replicas h t q) =
      halfAmplitude h t β F q.1 q.2.1 * star (halfAmplitude h t β F q.1 q.2.2) := by
  obtain ⟨first,last⟩ := observable_replicas pos even t half q
  have factor := boltzmann_glue pos even t β (prepare h t q.1 q.2.1) (prepare h t q.1 q.2.2)
    (prepared_common h t q.1 q.2.1 q.2.2)
  change Real.exp (-β*wilsonEnergy (replicas h t q)) = _ at factor
  simp only [observableWeight,first,last,factor,Complex.ofReal_mul,halfAmplitude,
    Complex.star_def,Complex.conj_ofReal,map_mul]
  ring

theorem site_square_integral {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h) (even : l.val=2*h)
    (t : Axis) (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsInvInvariant haar]
    {F : Configuration g l → ℂ} (half : HalfObservable h t F) :
    let π := Measure.pi (fun _ : Bond l => haar)
    Integrable (observableWeight t β F) π →
      (∫ U, observableWeight t β F U ∂π) =
        ((∫ B, ‖∫ U, halfAmplitude h t β F B U ∂π‖^2 ∂π : ℝ) : ℂ) := by
  let π := Measure.pi (fun _ : Bond l => haar)
  intro hi
  have mp := replicas_prior (g := g) pos even t haar
  let M := π.prod (π.prod π)
  have measured : AEStronglyMeasurable (observableWeight t β F) (M.map (replicas h t)) :=
    mp.map_eq.symm ▸ hi.aestronglyMeasurable
  have pull : (∫ U, observableWeight t β F U ∂π) =
      ∫ q, observableWeight t β F (replicas h t q) ∂M := by
    simpa only [mp.map_eq] using integral_map mp.measurable.aemeasurable measured
  rw [pull,integral_prod _ (mp.integrable_comp_of_integrable hi),←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with B
  change (∫ uv : Configuration g l × Configuration g l,
    observableWeight t β F (replicas h t (B,uv)) ∂π.prod π) = _
  simp_rw [split_observable_weight pos even t β half]
  rw [integral_prod_mul]
  change _ * (∫ U, star (halfAmplitude h t β F B U) ∂π) = _
  simp only [Complex.star_def,integral_conj,Complex.mul_conj',Complex.ofReal_pow]

end W9061591.WilsonReflection
end
