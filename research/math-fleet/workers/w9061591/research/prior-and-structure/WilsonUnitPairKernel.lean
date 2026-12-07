import WilsonPairFunctionals
import WilsonUnitDensity

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonReindex WilsonKernel MeasureTheory Filter
open scoped Topology

theorem unit_separated_pair_kernel (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    ∃ (φ : ℕ → ℕ) (sm : StrictMono φ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      let C := meshSubsequence (family g s haar hp hh) φ sm
      WilsonRegularity C ∧ ∀ d : Fin 2 → Directions,
        ∃ K : Points 2 → ℂ, AEStronglyMeasurable K volume ∧ (∀ x, ‖K x‖ ≤ 1) ∧
        ∀ t : WilsonFamily.SeparatedTest 2, Integrable (fun x => t x*K x) ∧
          ‖∫ x, t x*K x‖ ≤ (∫ x, ‖t x‖) ∧
          (∀ᶠ k : ℕ in atTop, C.suitable (ψ k) t) ∧ ∃ row : ℕ → ℂ,
            (∀ p, Tendsto (fun N => C.smear N p
              (fun a => standardizedTrace g s haar (d a).val.1 (d a).val.2) t) atTop (𝓝 (row p))) ∧
            Tendsto (fun k => row (ψ k)) atTop (𝓝 (∫ x, t x*K x)) := by
  obtain ⟨φ,sm,ψ,hψ,reg,func⟩ := all_L1_pair_functionals g hg s hs haar
  refine ⟨φ,sm,ψ,hψ,reg,?_⟩
  intro d
  obtain ⟨L,dom,seq⟩ := func d
  obtain ⟨K,mK,uK,repr⟩ := represent_by_unit_density L dom
  refine ⟨K,mK,uK,fun t => ?_⟩
  obtain ⟨hi,eq⟩ := repr t
  obtain ⟨suitable,row,inner,outer⟩ := seq t
  exact ⟨hi,eq ▸ dom t,suitable,row,inner,eq ▸ outer⟩

end W9061591.WilsonUV
