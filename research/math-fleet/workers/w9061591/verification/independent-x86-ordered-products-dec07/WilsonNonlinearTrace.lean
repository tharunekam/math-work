import WilsonConstantMomentLimit
import WilsonPatchWeakLimit

noncomputable section
namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonFreeEnergy MeasureTheory Filter
open scoped Topology BigOperators

abbrev NonlinearToken := Directions × ContinuousMap ℂ ℂ

def nonlinearProbe (g : GaugeGroup) (v : NonlinearToken) : LocalObservable g where
  value N p x U := v.2 ((normalizedBareTrace g v.1).value N p x U)
  continuous N p x := v.2.continuous.comp ((normalizedBareTrace g v.1).continuous N p x)
  invariant N p x t U := congrArg v.2 ((normalizedBareTrace g v.1).invariant N p x t U)
  localSupport := by
    obtain ⟨stencil,same⟩ := (normalizedBareTrace g v.1).localSupport
    refine ⟨stencil,?_⟩
    intro N p x
    dsimp only
    intro U V equal
    exact congrArg v.2 (same N p x U V equal)

def nonlinearFamily (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] : WilsonFamily g :=
  { family g s haar hp hh with
    Token := NonlinearToken
    insertion := fun N p v x => (nonlinearProbe g v).value N p x }

theorem nonlinearRegular (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (haar : Measure g.image)
    [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] : WilsonRegularity (nonlinearFamily g s haar) := by
  have h := family_regular g s hs haar hp hh
  exact ⟨h.running,fun N p v x => (nonlinearProbe g v).continuous N p x,
    fun N p v x t U => (nonlinearProbe g v).invariant N p x t U,fun v => (nonlinearProbe g v).localSupport⟩

theorem nonlinear_moment_limit (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {n : ℕ} (v : Fin n → NonlinearToken)
    (p : ℕ) (x : (N : ℕ) → Fin n → Site (latticeSize N p)) :
    Tendsto (fun N => (nonlinearFamily g s haar).finiteMoment N p v (x N)) atTop
      (𝓝 (∏ i, (v i).2 1)) := by
  let C := nonlinearFamily g s haar
  have reg := nonlinearRegular g s hs haar
  have run : Tendsto (fun N => C.beta N p) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [running_uniformly_large reg b] with N h
    exact h p
  let F := fun y : Fin n → g.image => ∏ i, (v i).2 (1 - (action (y i) : ℂ))
  have cont : Continuous F := by
    apply continuous_finsetProd _ fun i _ => (v i).2.continuous.comp ?_
    exact continuous_const.sub (Complex.continuous_ofReal.comp ((action_continuous g).comp (continuous_apply i)))
  have one : action (1 : g.image) = 0 := by
    exact le_antisymm (not_lt.mp (fun h => ((WilsonRigidity.positive_action_iff _).mp h) rfl))
      (WilsonNormalization.action_term_bounds _).1
  have cv := continuous_patch_expectation g haar (fun N => C.beta N p) run
    (fun N => latticeSize N p) x (fun _ i => (v i).1) F cont
  have eq : F (fun _ => 1) = ∏ i, (v i).2 1 := by
    simp only [F,one,Complex.ofReal_zero,sub_zero]
  rw [eq] at cv
  exact cv

theorem nonlinear_converges (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    (nonlinearFamily g s haar).Converges id (fun v _ => ∏ i, (v i).2 1) :=
  constant_limit_from_moments (nonlinearFamily g s haar) (fun v => ∏ i, (v i).2 1)
    (fun _ v p x => nonlinear_moment_limit g s hs haar v p x)

end W9061591.WilsonUV
end
