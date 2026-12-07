import WilsonBareHolonomy

namespace W9061591.WilsonFreeEnergy
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology BigOperators

theorem joint_plaquette_flatness (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {m : ℕ}
    {O : Set (Fin m → g.image)} (openO : IsOpen O) (oneO : (fun _ => 1) ∈ O)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ (l : ℕ+) (x : Fin m → Site l) (d : Fin m → Directions),
      (wilsonLaw g l β haar).real
        {U | (fun i => plaquette U (x i) (d i).val.1 (d i).val.2) ∉ O} < δ := by
  classical
  obtain ⟨V,hV,sub⟩ := isOpen_pi_iff'.mp openO _ oneO
  let A := ⋂ i, V i
  have openA : IsOpen A := isOpen_iInter_of_finite fun i => (hV i).1
  have oneA : (1 : g.image) ∈ A := mem_iInter.mpr fun i => (hV i).2
  let ε := δ/((m:ℝ)+1)
  have ep : 0 < ε := div_pos pos (by positivity)
  obtain ⟨B,cut⟩ := eventually_flat_plaquette g haar openA oneA ep
  refine ⟨B,?_⟩
  intro β hβ l x d
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let bad := fun i : Fin m =>
    {U : Configuration g l | plaquette U (x i) (d i).val.1 (d i).val.2 ∉ A}
  have contain : {U : Configuration g l | (fun i => plaquette U (x i) (d i).val.1 (d i).val.2) ∉ O} ⊆ ⋃ i, bad i := by
    intro U hu
    by_contra hn
    apply hu
    apply sub
    intro i _
    have h : plaquette U (x i) (d i).val.1 (d i).val.2 ∈ A := by
      by_contra nA
      exact hn (mem_iUnion.mpr ⟨i,nA⟩)
    exact mem_iInter.mp h i
  calc
    _ ≤ μ.real (⋃ i, bad i) := measureReal_mono contain
    _ ≤ ∑ i, μ.real (bad i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin m, ε := Finset.sum_le_sum fun i _ => (cut β hβ l (x i) (d i)).le
    _ = (m:ℝ)*ε := by simp
    _ < δ := by
      have eh : ((m:ℝ)+1)*ε = δ := by dsimp [ε]; field_simp [show (m:ℝ)+1 ≠ 0 by positivity]
      linarith

theorem continuous_patch_concentrates (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [Measure.IsOpenPosMeasure haar] {m : ℕ}
    {Y : Type*} [PseudoMetricSpace Y] (F : (Fin m → g.image) → Y) (cont : Continuous F)
    {ε δ : ℝ} (hp : 0 < ε) (hd : 0 < δ) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ (l : ℕ+) (x : Fin m → Site l) (d : Fin m → Directions),
      (wilsonLaw g l β haar).real
        {U | ε ≤ dist (F (fun i => plaquette U (x i) (d i).val.1 (d i).val.2))
          (F (fun _ => 1))} < δ := by
  have inball : (fun _ : Fin m => (1 : g.image)) ∈ F ⁻¹' Metric.ball (F (fun _ => 1)) ε :=
    Metric.mem_ball_self hp
  obtain ⟨B,cut⟩ := joint_plaquette_flatness g haar
    (Metric.isOpen_ball.preimage cont) inball hd
  refine ⟨B,fun β hβ l x d => ?_⟩
  simpa only [Set.mem_preimage,Metric.mem_ball,not_lt] using cut β hβ l x d

end W9061591.WilsonFreeEnergy
