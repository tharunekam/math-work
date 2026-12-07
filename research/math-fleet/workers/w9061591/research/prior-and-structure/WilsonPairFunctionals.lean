import WilsonAllPairLimits
import WilsonQuadratureL1

namespace W9061591.WilsonQuadrature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped Topology BigOperators

theorem smear_add {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (a b : WilsonFamily.SeparatedTest n) :
    C.smear N p v (a+b) = C.smear N p v a + C.smear N p v b := by
  unfold WilsonFamily.smear
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact add_mul _ _ _

theorem smear_smul {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (c : ℂ) (t : WilsonFamily.SeparatedTest n) :
    C.smear N p v (c • t) = c * C.smear N p v t := by
  unfold WilsonFamily.smear
  have point (x : Fin n → Site (C.period p*C.denominator N)) :
      (c • t) (WithLp.toLp 2 (fun i => C.place N p (x i))) * C.finiteMoment N p v x =
      c * (t (WithLp.toLp 2 (fun i => C.place N p (x i))) * C.finiteMoment N p v x) := by
    change (c * _) * _ = c * (_ * _)
    exact mul_assoc _ _ _
  simp_rw [point]
  rw [← Finset.mul_sum]
  ring

theorem limiting_functional {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (v : Fin n → C.Token)
    (ψ : ℕ → ℕ) (hb : ∀ N p x, ‖C.finiteMoment N p v x‖ ≤ 1)
    (cv : ∀ t : WilsonFamily.SeparatedTest n, ∃ (row : ℕ → ℂ) (z : ℂ),
      (∀ p, Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
      Tendsto (fun k => row (ψ k)) atTop (𝓝 z)) :
    ∃ L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ, (∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) ∧
      ∀ t, ∃ row : ℕ → ℂ,
        (∀ p, Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (ψ k)) atTop (𝓝 (L t)) := by
  choose row z hin hout using cv
  have add (a b : WilsonFamily.SeparatedTest n) : z (a+b) = z a+z b := by
    have e (p : ℕ) : row (a+b) p = row a p+row b p :=
      tendsto_nhds_unique (hin _ p) (by simpa only [smear_add] using (hin a p).add (hin b p))
    exact tendsto_nhds_unique (hout _) (by simpa only [e] using (hout a).add (hout b))
  have scal (c : ℂ) (a : WilsonFamily.SeparatedTest n) : z (c • a) = c * z a := by
    have e (p : ℕ) : row (c • a) p = c*row a p :=
      tendsto_nhds_unique (hin _ p) (by simpa only [smear_smul] using (hin a p).const_mul c)
    exact tendsto_nhds_unique (hout _) (by simpa only [e] using (hout a).const_mul c)
  let L : WilsonFamily.SeparatedTest n →ₗ[ℂ] ℂ :=
    { toFun := z, map_add' := add, map_smul' := scal }
  exact ⟨L,fun t => iterated_L1_bound C v t hb (hin t) (hout t),fun t => ⟨row t,hin t,hout t⟩⟩

end W9061591.WilsonQuadrature

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonReindex WilsonQuadrature MeasureTheory Filter
open scoped Topology

theorem all_L1_pair_functionals (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure] :
    ∃ (φ : ℕ → ℕ) (sm : StrictMono φ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      let C := meshSubsequence (family g s haar hp hh) φ sm
      WilsonRegularity C ∧ ∀ d : Fin 2 → Directions,
        ∃ L : WilsonFamily.SeparatedTest 2 →ₗ[ℂ] ℂ, (∀ t, ‖L t‖ ≤ ∫ x, ‖t x‖) ∧
        ∀ t, (∀ᶠ k : ℕ in atTop, C.suitable (ψ k) t) ∧ ∃ row : ℕ → ℂ,
          (∀ p, Tendsto (fun N => C.smear N p
            (fun a => standardizedTrace g s haar (d a).val.1 (d a).val.2) t) atTop (𝓝 (row p))) ∧
          Tendsto (fun k => row (ψ k)) atTop (𝓝 (L t)) := by
  obtain ⟨φ,sm,ψ,sψ,reg,lim⟩ := all_separated_pair_limits g hg s hs haar
  let C := meshSubsequence (family g s haar hp hh) φ sm
  refine ⟨φ,sm,ψ,sψ,reg,?_⟩
  intro d
  let v : Fin 2 → C.Token := fun a => by
    change LocalObservable g
    exact standardizedTrace g s haar (d a).val.1 (d a).val.2
  have hb (N p : ℕ) (x) : ‖C.finiteMoment N p v x‖ ≤ 1 :=
    pair_moment_bound g hg s hs.le haar (φ N) ⟨p,d,0⟩ x
  obtain ⟨L,norm,seq⟩ := limiting_functional C v ψ hb (fun t => (lim d t).2)
  exact ⟨L,norm,fun t => ⟨(lim d t).1,seq t⟩⟩

end W9061591.WilsonUV
