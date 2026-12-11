import W863ProjectiveAtlas
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! Holomorphic coordinate changes for the registered projective charts. The
projector itself is only real smooth. On an ordinary affine projective patch
we replace it by the holomorphic ratios of homogeneous coordinates and apply
the complex inverse chain rule there. -/

namespace W863ComplexAtlas

open Set Filter
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863ProjectiveAtlas
open scoped Topology Manifold ContDiff

noncomputable def normalized {n : ℕ} (j : Fin (n+1)) (z : Fin (n+1) → ℂ) :
    Fin (n+1) → ℂ := fun i => z i / z j

theorem normalized_ne_zero {n : ℕ} (j : Fin (n+1)) {z : Fin (n+1) → ℂ} (hj : z j ≠ 0) :
    normalized j z ≠ 0 := by
  intro h
  have eqn := congrFun h j
  change z j / z j = 0 at eqn
  exact one_ne_zero ((div_self hj).symm.trans eqn)

/-- Normalized coordinates coincide for equal projectors by the upstream
nonzero scalar-multiple criterion. Even a zero denominator agrees on both sides. -/
theorem normalized_eq {n : ℕ} (j : Fin (n+1)) {z w : Fin (n+1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (he : projPt z = projPt w) :
    normalized j z = normalized j w := by
  obtain ⟨a,ha,h⟩ := (projPt_eq_iff hz hw).mp he
  funext i
  change z i / z j = w i / w j
  rw [h i, h j, mul_div_mul_left _ _ ha]

theorem projector_normalized {n : ℕ} (j : Fin (n+1)) {z : Fin (n+1) → ℂ} (hj : z j ≠ 0) :
    projPt (normalized j z) = projPt z := by
  have hz : z ≠ 0 := fun h => hj (congrFun h j)
  apply (projPt_eq_iff (normalized_ne_zero j hj) hz).mpr
  refine ⟨(z j)⁻¹, inv_ne_zero hj, fun i => ?_⟩
  exact (div_eq_mul_inv _ _).trans (mul_comm _ _)

variable {n d : ℕ} {X : Set (HSpace n)}

noncomputable def affineMap (c : Data d X) (j : Fin (n+1)) :
    HChartSpace d → Fin (n+1) → ℂ := fun p => normalized j (c.z p)

theorem affineMap_diff (c : Data d X) (j : Fin (n+1)) {p : HChartSpace d}
    (hp : p ∈ c.U) (hj : c.z p j ≠ 0) : DifferentiableAt ℂ (affineMap c j) p := by
  have dz := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp)
  have coord (i : Fin (n+1)) : DifferentiableAt ℂ (fun t => c.z t i) p := by
    have hi : DifferentiableAt ℂ (fun v : Fin (n+1) → ℂ => v i) (c.z p) :=
      differentiableAt_apply (𝕜 := ℂ) i (c.z p)
    exact hi.comp p dz
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℂ (fun t : HChartSpace d => c.z t i / c.z t j) p
  simpa only [div_eq_mul_inv] using (coord i).fun_mul ((coord j).fun_inv hj)

/-- Real projector injectivity forces complex-rank injectivity of the ratio
map. The real derivative of the original projector map factors through the
restricted complex derivative of the ratio map. -/
theorem affineMap_injective (c : Data d X) (j : Fin (n+1)) {p : HChartSpace d}
    (hp : p ∈ c.U) (hj : c.z p j ≠ 0) :
    Function.Injective (fderiv ℂ (affineMap c j) p) := by
  let q := affineMap c j
  have dq := (affineMap_diff c j hp hj).hasFDerivAt
  have nz : q p ≠ 0 := normalized_ne_zero j hj
  have dp := (W863SmoothChartLift.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have cz : ContinuousAt (fun t => c.z t j) p :=
    (continuous_apply j).continuousAt.comp (c.lift.2.1.differentiableAt
      (c.lift.1.mem_nhds hp)).continuousAt
  have germ : projPt ∘ q =ᶠ[𝓝 p] c.geom := by
    filter_upwards [cz.eventually_ne hj] with y hy
    exact projector_normalized j hy
  have D := ((dp.hasFDerivAt.comp p (dq.restrictScalars ℝ)).congr_of_eventuallyEq germ.symm).fderiv
  have inj := c.injective p hp
  change Function.Injective (fderiv ℝ c.geom p) at inj
  rw [D] at inj
  exact fun a b hab => inj (congrArg (fderiv ℝ projPt (q p)) hab)

/-- Complex differentiability of the actual transition of the two registered
open partial homeomorphisms on its actual open source. -/
theorem transition (c b : Data d X) :
    DifferentiableOn ℂ (c.chart.symm.trans b.chart) (c.chart.symm.trans b.chart).source := by
  let e := c.chart.symm.trans b.chart
  have image (t : HChartSpace d) (ht : t ∈ e.source) : b.geom (e t) = c.geom t := by
    have hV : (c.param t).val ∈ b.V := ht.2
    exact (b.section_on ⟨(c.param t).property,hV⟩).2.trans (c.param_val ht.1)
  intro p hp
  have hc : p ∈ c.U := hp.1
  have hb : e p ∈ b.U := b.chart.map_source hp.2
  have nz := (b.lift.2.2 (e p) hb).1
  obtain ⟨j,hj⟩ : ∃ j : Fin (n+1), b.z (e p) j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨a,_,mul⟩ := (projPt_eq_iff nz (c.lift.2.2 p hc).1).mp (image p hp)
  have hcj : c.z p j ≠ 0 := fun h => hj (by rw [mul j,h,mul_zero])
  have hloc : affineMap b j ∘ e =ᶠ[𝓝 p] affineMap c j := by
    filter_upwards [e.open_source.mem_nhds hp] with t ht
    exact normalized_eq j (b.lift.2.2 _ (b.chart.map_source ht.2)).1
      (c.lift.2.2 t ht.1).1 (image t ht)
  obtain ⟨L,left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (affineMap_injective b j hb hj)
  exact ((affineMap_diff b j hb hj).hasFDerivAt.of_comp_of_leftInverse
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hp))
    (affineMap_diff c j hc hcj).hasFDerivAt hloc (f'symm := L) left).differentiableAt.differentiableWithinAt

theorem transition_smooth (c b : Data d X) :
    ContDiffOn ℂ ∞ (c.chart.symm.trans b.chart) (c.chart.symm.trans b.chart).source :=
  W863HolomorphicCharts.complex_smooth (c.chart.symm.trans b.chart).open_source (transition c b)

/-- The same registered charts form a complex manifold with holomorphic
transition maps. The Lean regularity index here is C∞ over the complex field. -/
theorem manifold (hX : SmoothProj n d X) :
    letI := charted hX
    IsManifold 𝓘(ℂ, HChartSpace d) ∞ X := by
  let := charted hX
  apply isManifold_of_contDiffOn
  intro e e' hc hb
  change e ∈ range (Data.chart (d := d) (X := X)) at hc
  change e' ∈ range (Data.chart (d := d) (X := X)) at hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨b,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ, id_eq] using transition_smooth c b

end W863ComplexAtlas
