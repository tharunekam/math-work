import W863SimultaneousPullback
import W863FiniteFormRecovery
import W863ChartInverse

/-! Staged adapter from compatible intrinsic coefficients to local and global
ambient extensions. No native verdict. -/
namespace W863LocalChartForms

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas
open Set Filter
open scoped Topology ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- Compatibility uses the real derivative of the transition in the actual
chart coordinates. It is a hypothesis on intrinsic coefficients. -/
def Compatible (β : Data d X → AmbientForm (HChartSpace d) j) : Prop :=
  ∀ (b c : Data d X) q, q ∈ b.U → b.geom q ∈ c.V →
    β b q = (β c (c.coord (b.geom q))).compContinuousLinearMap
      (fderiv ℝ (c.coord ∘ b.geom) q)

/-- A smooth relative inverse can be restricted to one open neighborhood
where its values remain in the chart domain and it agrees on X. -/
theorem open_relative_inverse (c : Data d X) {p : HChartSpace d}
    (hp : p ∈ c.U) :
    ∃ (H : HSpace n → HChartSpace d) (O : Set (HSpace n)),
      IsOpen O ∧ c.geom p ∈ O ∧ ContDiffOn ℝ ∞ H O ∧
      MapsTo H O c.U ∧ O ⊆ c.V ∧
      ∀ y ∈ O, y ∈ X → H y = c.coord y := by
  have hg : ContDiffOn ℝ ∞ c.geom c.U :=
    W863HolomorphicCharts.projected c.lift
  have himage : c.geom '' c.U = X ∩ c.V := c.image
  have hh : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [himage]
    exact c.continuousCoord
  obtain ⟨H,O₀,hO₀,hH,hr⟩ :=
    W863ChartInverse.relative_inverse c.lift.1 hg hp (c.injective p hp) hh c.left
  let S : Set (HSpace n) := {y | y ∈ c.geom '' c.U → H y = c.coord y}
  have hS : S ∈ 𝓝 (c.geom p) := eventually_nhdsWithin_iff.mp hr
  have hs₀ : c.geom p ∈ S := mem_of_mem_nhds hS
  have he : H (c.geom p) = p :=
    (hs₀ ⟨p,hp,rfl⟩).trans (c.left p hp)
  have hc : ContinuousAt H (c.geom p) := (hH.contDiffAt hO₀).continuousAt
  have hpre : H ⁻¹' c.U ∈ 𝓝 (c.geom p) := by
    apply hc
    rw [he]
    exact c.lift.1.mem_nhds hp
  have hv : c.V ∈ 𝓝 (c.geom p) := c.openV.mem_nhds (c.geom_mem hp).2
  have hN : O₀ ∩ S ∩ c.V ∩ (H ⁻¹' c.U) ∈ 𝓝 (c.geom p) :=
    inter_mem (inter_mem (inter_mem hO₀ hS) hv) hpre
  obtain ⟨O,hsub,ho,hpO⟩ := mem_nhds_iff.mp hN
  refine ⟨H,O,ho,hpO,hH.mono (fun y hy => (hsub hy).1.1.1),
    (fun y hy => (hsub hy).2), (fun y hy => (hsub hy).1.2), ?_⟩
  intro y hy hyX
  have hy' := hsub hy
  apply hy'.1.1.2
  rw [himage]
  exact ⟨hyX,hy'.1.2⟩

/-- A local ambient extension simultaneously meets all chart constraints,
not just the chosen chart's constraint. -/
theorem local_solution (β : Data d X → AmbientForm (HChartSpace d) j)
    (smooth : ∀ c, ContDiffOn ℝ ∞ (β c) c.U)
    (compat : Compatible β) (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    ∃ O ∈ 𝓝 (c.geom p), ∃ α : AmbientForm (HSpace n) j,
      ContDiffOn ℝ ∞ α O ∧
        ∀ (b : Data d X) q, q ∈ b.U → b.geom q ∈ O →
          (α (b.geom q)).compContinuousLinearMap (fderiv ℝ b.geom q) = β b q := by
  obtain ⟨H,O,ho,hpO,hH,hmap,hV,heq⟩ := open_relative_inverse c hp
  let α : AmbientForm (HSpace n) j :=
    fun y => (β c (H y)).compContinuousLinearMap (fderiv ℝ H y)
  have hβ : ContDiffOn ℝ ∞ (fun y => β c (H y)) O :=
    (smooth c).comp hH hmap
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ H) O :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hH).2
  have hα : ContDiffOn ℝ ∞ α O :=
    W863FiniteFormRecovery.alternating_pullback_on_finite _ _ hβ hD
  refine ⟨O,ho.mem_nhds hpO,α,hα,?_⟩
  intro b q hq hqO
  have bg : ContDiffOn ℝ ∞ b.geom b.U := W863HolomorphicCharts.projected b.lift
  have bd : DifferentiableAt ℝ b.geom q :=
    (bg.contDiffAt (b.lift.1.mem_nhds hq)).differentiableAt (by simp)
  have Hd : DifferentiableAt ℝ H (b.geom q) :=
    (hH.contDiffAt (ho.mem_nhds hqO)).differentiableAt (by simp)
  have germ : H ∘ b.geom =ᶠ[𝓝 q] c.coord ∘ b.geom := by
    filter_upwards [b.lift.1.mem_nhds hq,
      bd.continuousAt (ho.mem_nhds hqO)] with t ht htO
    exact heq (b.geom t) htO (b.geom_mem ht).1
  change ((β c (H (b.geom q))).compContinuousLinearMap (fderiv ℝ H (b.geom q))).compContinuousLinearMap
    (fderiv ℝ b.geom q) = β b q
  exact (W863SimultaneousPullback.pullback_of_germ (β c) bd Hd germ).trans
    (compat b c q hq (hV hqO)).symm

/-- Conditional ambient extension for the complete registered chart family.
No intrinsic harmonic-coefficient existence or de Rham theorem is assumed
proved by this adapter. -/
theorem extend_compatible (hX : SmoothProj n d X) (closed : IsClosed X)
    (β : Data d X → AmbientForm (HChartSpace d) j)
    (smooth : ∀ c, ContDiffOn ℝ ∞ (β c) c.U)
    (compat : Compatible β) :
    ∃ form : AmbientForm (HSpace n) j, ContDiff ℝ ∞ form ∧
      ∀ (c : Data d X) p, p ∈ c.U →
        (form (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p := by
  apply W863SimultaneousPullback.extend_chart_pullbacks closed β
  intro x
  obtain ⟨c,hc⟩ := exists_center hX x
  have hxV : x.val ∈ c.V := by
    rw [← hc]
    exact c.base_mem
  obtain ⟨hp,he⟩ := c.section_on ⟨x.property,hxV⟩
  simpa only [he] using local_solution β smooth compat c hp

end W863LocalChartForms
