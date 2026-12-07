import WilsonProbeLipschitz
import WilsonSeparableLimits

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonReindex WilsonLimits WilsonTestBlocks MeasureTheory Filter Set
open scoped Topology

theorem all_separated_pair_limits (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    ∃ (φ : ℕ → ℕ) (sm : StrictMono φ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      let C := meshSubsequence (family g s haar hp hh) φ sm
      WilsonRegularity C ∧ ∀ (d : Fin 2 → Directions) (t : WilsonFamily.SeparatedTest 2),
        (∀ᶠ k : ℕ in atTop, C.suitable (ψ k) t) ∧ ∃ (row : ℕ → ℂ) (z : ℂ),
        (∀ p, Tendsto (fun N => C.smear N p (fun a =>
          standardizedTrace g s haar (d a).val.1 (d a).val.2) t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (ψ k)) atTop (𝓝 z) := by
  let X := fun j : Label => Block j.1
  let ev := observable g s haar
  obtain ⟨φ,ψ,hφ,hψ,row,lim,inside,outside⟩ := iterated_for_separable_tests X ev
    (fun j => (2*(j.1:ℝ)+1)^8) (fun _ => by positivity)
    (observable_lipschitz g hg s hs.le haar) (observable_bounded g hg s hs.le haar)
  refine ⟨φ,hφ,ψ,hψ,regular (family_regular g s hs haar hp hh) φ hφ,?_⟩
  intro d t
  obtain ⟨r,hr⟩ := support_radius_all t
  let H : Supported r t := fun x hx => hr x (subset_tsupport _ hx)
  let f := pack r t H
  let j : Label := (r,d)
  refine ⟨hψ.tendsto_atTop.eventually (eventually_suitable (family g s haar hp hh) t),
    fun p => row p j f,lim j f,?_,outside j f⟩
  intro p
  have cv := inside p j f
  change Tendsto (fun n => pairSmear g s haar (φ n) ⟨p,d,(representative f).val⟩) atTop (𝓝 (row p j f)) at cv
  rw [show (representative f).val = t from pack_repr r t H] at cv
  exact cv

end W9061591.WilsonUV
