import WilsonQuadratureGrid

namespace W9061591.WilsonQuadrature
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators

private noncomputable def gridMean {n : ℕ} (period : ℕ+) (F : (Flat n → ℝ) → ℝ) (d : ℕ) : ℝ :=
  (∑' x : ↑(ballBox period n ∩ scaledGrid (Flat n) d), F x) / (d : ℝ)^Fintype.card (Flat n)

private theorem gridMean_limit {n : ℕ} (p : ℕ+) (F : (Flat n → ℝ) → ℝ) (hc : Continuous F) :
    Tendsto (gridMean p F) atTop (𝓝 (∫ x in ballBox p n, F x)) :=
  tendsto_tsum_div_pow_atTop_integral _ _ hc Metric.isBounded_closedBall
    Metric.isClosed_closedBall.measurableSet (box_frontier p n)

private theorem axis_card (n : ℕ) : Fintype.card (Flat n) = 4*n := by
  simp [Flat,Axis,Fintype.card_sigma,Nat.mul_comm]

theorem single_mesh_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (bound : ∀ x, ‖C.finiteMoment N p v x‖ ≤ 1) :
    ‖C.smear N p v t‖ ≤ gridMean (C.period p) (fun y => ‖t (coordinates n y)‖) (C.denominator N).val := by
  let d := (C.denominator N).val
  let F : (Flat n → ℝ) → ℝ := fun y => ‖t (coordinates n y)‖
  let f := fun x : Fin n → Site (C.period p*C.denominator N) =>
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x
  have hterm (x : Fin n → Site (C.period p*C.denominator N)) : ‖f x‖ ≤ F (flat C N p x) := by
    dsimp only [f,F]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (bound x) (norm_nonneg _)).trans_eq (mul_one _)
  have hsum : ‖∑ x, f x‖ ≤ ∑' x : ↑(ballBox (C.period p) n ∩ scaledGrid (Flat n) d), F x :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => hterm x))).trans
      (torus_sum_le C N p n F (fun _ => norm_nonneg _))
  have mesh : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  change ‖(C.mesh N : ℂ)^(4*n) * ∑ x, f x‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg mesh]
  calc
    _ ≤ (C.mesh N)^(4*n) * (∑' x : ↑(ballBox (C.period p) n ∩ scaledGrid (Flat n) d), F x) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg mesh _)
    _ = _ := by rw [gridMean,axis_card,WilsonFamily.mesh,inv_pow,div_eq_inv_mul]

theorem mesh_limit_L1_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (p : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (bound : ∀ N x, ‖C.finiteMoment N p v x‖ ≤ 1) {z : ℂ}
    (cv : Tendsto (fun N => C.smear N p v t) atTop (𝓝 z)) :
    ‖z‖ ≤ ∫ x, ‖t x‖ := by
  let F : (Flat n → ℝ) → ℝ := fun y => ‖t (coordinates n y)‖
  have hc : Continuous F := ((map_continuous t).comp (coordinates n).continuous).norm
  have integ : Integrable (fun x => ‖t x‖) :=
    ((map_continuous t).integrable_of_hasCompactSupport (TestFunctionClass.map_hasCompactSupport t)).norm
  have hi : Integrable F :=
    ((coordinates_volume n).integrable_comp_emb (coordinates n).measurableEmbedding).mpr integ
  calc
    ‖z‖ ≤ ∫ x in ballBox (C.period p) n, F x :=
      le_of_tendsto_of_tendsto' cv.norm ((gridMean_limit (C.period p) F hc).comp C.denominatorStrict.tendsto_atTop)
        (fun N => single_mesh_bound C N p v t (bound N))
    _ ≤ ∫ x, F x := setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)
    _ = _ := (coordinates_volume n).integral_comp (coordinates n).measurableEmbedding (fun x => ‖t x‖)

theorem iterated_L1_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ}
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n)
    (bound : ∀ N p x, ‖C.finiteMoment N p v x‖ ≤ 1) {z : ℂ} {row : ℕ → ℂ} {ψ : ℕ → ℕ}
    (inside : ∀ p, Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p)))
    (outside : Tendsto (fun k => row (ψ k)) atTop (𝓝 z)) :
    ‖z‖ ≤ ∫ x, ‖t x‖ :=
  le_of_tendsto_of_tendsto' outside.norm tendsto_const_nhds
    (fun k => mesh_limit_L1_bound C (ψ k) v t (fun N => bound N _) (inside _))

end W9061591.WilsonQuadrature
