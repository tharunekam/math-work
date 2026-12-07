import WilsonFreeEnergy
import Mathlib.Topology.Constructions.SumProd
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A lower bound for the finite Wilson partition function

The same open neighborhood of the group identity controls every plaquette
on every lattice. The volume dependence is explicit in the numbers of
links and plaquettes.
-/

namespace W9061591.WilsonFreeEnergy

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable def action {g : GaugeGroup} (u : g.image) : ℝ :=
  1-u.val.val.trace.re/((g.n+1 : ℕ) : ℝ)

theorem action_one (g : GaugeGroup) : action (1 : g.image) = 0 := by
  change 1 - (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re / _ = 0
  have ht : (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ).trace.re = ((g.n+1:ℕ):ℝ) := by simp
  rw [ht, div_self (by positivity), sub_self]

theorem action_continuous (g : GaugeGroup) : Continuous (@action g) :=
  continuous_const.sub ((Complex.continuous_re.comp
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)).div_const _)

private theorem four_neighborhood {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : G → ℝ) (hf : Continuous f) (hone : f 1 = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : Set G, IsOpen B ∧ 1 ∈ B ∧
      ∀ (a b c d : G), a ∈ B → b ∈ B → c ∈ B → d ∈ B → f (a*(b*(c⁻¹*d⁻¹))) < ε := by
  let F := fun z : (G × G) × (G × G) => f (z.1.1 * (z.1.2 * (z.2.1⁻¹ * z.2.2⁻¹)))
  have hF : Continuous F := hf.comp
    ((continuous_fst.comp continuous_fst).mul ((continuous_snd.comp continuous_fst).mul
      ((continuous_fst.comp continuous_snd).inv.mul (continuous_snd.comp continuous_snd).inv)))
  have hs : F ⁻¹' Iio ε ∈ 𝓝 (((1,1),(1,1)) : (G × G) × (G × G)) := by
    apply (isOpen_Iio.preimage hF).mem_nhds
    change f (1*(1*(1⁻¹*1⁻¹))) < ε
    simpa only [inv_one,mul_one,hone] using pos
  obtain ⟨P,Q,oP,hP,oQ,hQ,hinc⟩ := mem_nhds_prod_iff'.mp hs
  obtain ⟨A,B,oA,hA,oB,hB,hAB⟩ := mem_nhds_prod_iff'.mp (oP.mem_nhds hP)
  obtain ⟨C,D,oC,hC,oD,hD,hCD⟩ := mem_nhds_prod_iff'.mp (oQ.mem_nhds hQ)
  refine ⟨(A ∩ B) ∩ (C ∩ D), (oA.inter oB).inter (oC.inter oD),
    ⟨⟨hA,hB⟩,hC,hD⟩, ?_⟩
  intro a b c d ha hb hc hd
  have hp : (a,b) ∈ P := hAB (show (a,b) ∈ A ×ˢ B from ⟨ha.1.1,hb.1.2⟩)
  have hq : (c,d) ∈ Q := hCD (show (c,d) ∈ C ×ˢ D from ⟨hc.2.1,hd.2.2⟩)
  exact hinc (show ((a,b),(c,d)) ∈ P ×ˢ Q from ⟨hp,hq⟩)

theorem identity_neighborhood (g : GaugeGroup) {ε : ℝ} (pos : 0 < ε) :
    ∃ B : Set g.image, IsOpen B ∧ 1 ∈ B ∧
      ∀ (a b c d : g.image), a ∈ B → b ∈ B → c ∈ B → d ∈ B →
        action (a*(b*(c⁻¹*d⁻¹))) < ε :=
  four_neighborhood action (action_continuous g) (action_one g) pos

theorem partition_lower_bound (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {ε : ℝ} (pos : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (l : ℕ+) (β : ℝ), 0 ≤ β →
      b ^ Fintype.card (Site l × Axis) *
        Real.exp (-β * (Fintype.card (Site l × Directions) * ε)) ≤
      ∫ U : Configuration g l, Real.exp (-β * wilsonEnergy U)
        ∂Measure.pi (fun _ : Site l × Axis => haar) := by
  obtain ⟨B,oB,oneB,localBound⟩ := identity_neighborhood g pos
  have bpos : 0 < haar.real B := ENNReal.toReal_pos (oB.measure_pos haar ⟨1,oneB⟩).ne' (measure_ne_top _ _)
  have ble : haar.real B ≤ 1 := by simp
  refine ⟨haar.real B,bpos,ble,?_⟩
  intro l β hβ
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let S : Set (Configuration g l) := univ.pi (fun _ => B)
  have hS : MeasurableSet S := MeasurableSet.pi countable_univ (fun _ _ => oB.measurableSet)
  have cardS : μ.real S = (haar.real B) ^ Fintype.card (Site l × Axis) := by
    simp [measureReal_def,μ,S,Measure.pi_pi]
  let P : ℝ := Fintype.card (Site l × Directions)
  have hw (U : Configuration g l) (hU : U ∈ S) : wilsonEnergy U ≤ P*ε := by
    calc
      _ ≤ ∑ _ : Site l × Directions, ε := by
        apply Finset.sum_le_sum
        intro t _
        exact (localBound _ _ _ _ (hU _ (mem_univ _)) (hU _ (mem_univ _))
          (hU _ (mem_univ _)) (hU _ (mem_univ _))).le
      _ = _ := by simp [P]
  let w := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  have hi : Integrable w μ := WilsonNormalization.boltzmann_integrable β μ
  have low : ∀ U ∈ S, Real.exp (-β*(P*ε)) ≤ w U := fun U hU =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hw U hU) (neg_nonpos.mpr hβ))
  calc
    _ = ∫ _U in S, Real.exp (-β*(P*ε)) ∂μ := by rw [setIntegral_const,cardS,smul_eq_mul]
    _ ≤ ∫ U in S, w U ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hS low
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)

end W9061591.WilsonFreeEnergy
