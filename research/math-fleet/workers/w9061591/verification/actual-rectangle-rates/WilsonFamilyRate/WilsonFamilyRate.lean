import WilsonMeanActionRate
import WilsonRunningFlatness

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory Filter Set
open scoped Topology BigOperators

private theorem int_action {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (x : Site l) (d : Directions) :
    Integrable (fun U => action (plaquette U x d.val.1 d.val.2)) (wilsonLaw g l β haar) := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  have := WilsonNormalization.law_probability (l := l) β haar
  have hc : Continuous (fun U : Configuration g l => plaquette U x d.val.1 d.val.2) := by
    dsimp [plaquette]; fun_prop
  exact ((action_continuous g).comp hc).integrable_of_hasCompactSupport isClosed_closure.isCompact

theorem running_average_rate {g : GaugeGroup} {C : WilsonFamily g} (reg : WilsonRegularity C) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      let L := Real.log ((C.denominator N).val : ℝ)
      let D := ((g.n+1 : ℕ) : ℝ)
      (s/2)*L * averageAction (C.period p * C.denominator N) (C.beta N p) C.haar
        ≤ 4*D + (4/3:ℝ)*D^2*Real.log ((15/2:ℝ)*s*L) := by
  have := C.probability
  obtain ⟨s,hs,ratio⟩ := reg.running
  refine ⟨s,hs,?_⟩
  let L := fun N => Real.log ((C.denominator N).val : ℝ)
  let D : ℝ := ((g.n+1 : ℕ):ℝ)
  have growth : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  filter_upwards [ratio (s/2) (half_pos hs),growth.eventually (eventually_gt_atTop 0),
    running_uniformly_large reg 1] with N r hL hlarge
  intro p
  let β := C.beta N p
  let l := C.period p*C.denominator N
  have near : |β/L N-s| < s/2 := by simpa only [β,L,WilsonFamily.mesh,inv_inv] using r p
  have low : (s/2)*L N ≤ β := ((lt_div_iff₀ hL).mp (by linarith [(abs_lt.mp near).1])).le
  have high : β ≤ (3*s/2)*L N := ((div_lt_iff₀ hL).mp (by linarith [(abs_lt.mp near).2])).le
  have hβ : 1 ≤ β := hlarge p
  have logle := Real.log_le_log (by linarith : 0 < 5*β)
    (show 5*β ≤ (15/2:ℝ)*s*L N by linarith only [high])
  have direct := (le_div_iff₀ (by linarith : 0 < β)).mp (mean_action_rate g C.haar l β hβ)
  calc
    _ ≤ β * averageAction l β C.haar :=
      mul_le_mul_of_nonneg_right low (averageAction_nonneg l β C.haar)
    _ ≤ 4*D + (4/3:ℝ)*D^2*Real.log (5*β) := by rwa [mul_comm]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left logle (show 0 ≤ (4/3:ℝ)*D^2 by positivity))

theorem plaquette_tail_rate {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β : ℝ) (hβ : 1 ≤ β) (x : Site l) (d : Directions) (η : ℝ) :
    η*(wilsonLaw g l β haar).real {U | η ≤ action (plaquette U x d.val.1 d.val.2)} ≤
      6*((4*((g.n+1:ℕ):ℝ)+(4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β) := by
  let F := fun U : Configuration g l => action (plaquette U x d.val.1 d.val.2)
  have pos : ∀ᵐ U ∂(wilsonLaw g l β haar), 0 ≤ F U := Eventually.of_forall
    (fun U => (WilsonNormalization.action_term_bounds _).1)
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := wilsonLaw g l β haar)
    pos (int_action β haar x d) η
  exact (mark.trans (plaquette_action_bound β haar x d)).trans
    (mul_le_mul_of_nonneg_left (mean_action_rate g haar l β hβ) (by norm_num))

theorem joint_plaquette_tail {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (l : ℕ+) (β : ℝ) (hβ : 1 ≤ β) {n : ℕ} (x : Fin n → Site l)
    (d : Fin n → Directions) {η : ℝ} (hη : 0 ≤ η) :
    η*(wilsonLaw g l β haar).real {U | ∃ i, η ≤ action (plaquette U (x i) (d i).val.1 (d i).val.2)}
      ≤ (n:ℝ)*(6*((4*((g.n+1:ℕ):ℝ)+(4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β)) := by
  let μ := wilsonLaw g l β haar
  let S := fun i : Fin n => {U : Configuration g l |
    η ≤ action (plaquette U (x i) (d i).val.1 (d i).val.2)}
  let B := 6*((4*((g.n+1:ℕ):ℝ)+(4/3:ℝ)*((g.n+1:ℕ):ℝ)^2*Real.log (5*β))/β)
  have union_eq : {U | ∃ i, η ≤ action (plaquette U (x i) (d i).val.1 (d i).val.2)} = ⋃ i, S i := by
    ext U
    simp [S]
  rw [union_eq]
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  calc
    _ ≤ η*(∑ i, μ.real (S i)) := mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le S) hη
    _ = ∑ i, η*μ.real (S i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => plaquette_tail_rate haar l β hβ (x i) (d i) η
    _ = _ := by simp [B]

end W9061591.WilsonQuantization
