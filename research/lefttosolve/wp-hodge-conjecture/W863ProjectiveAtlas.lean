import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import W863HolomorphicCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩

noncomputable def param (c : Data d X) (p : HChartSpace d) : X := by
  classical
  exact if h : p ∈ c.U then ⟨c.geom p, (c.geom_mem h).1⟩ else c.base

theorem param_val (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    (c.param p).val = c.geom p := by
  classical
  simp [param, hp]

theorem continuous_param (c : Data d X) : ContinuousOn c.param c.U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cf : Continuous (fun p : c.U => c.geom p.val) :=
    (W863HolomorphicCharts.projected c.lift).continuousOn.domRestrict
  have ce : c.U.domRestrict c.param = fun p : c.U => (⟨c.geom p.val, (c.geom_mem p.property).1⟩ : X) := by
    funext p
    exact Subtype.ext (c.param_val p.property)
  rw [ce]
  exact cf.subtype_mk _

noncomputable def chart (c : Data d X) : OpenPartialHomeomorph X (HChartSpace d) where
  toFun := fun x => c.coord x.val
  invFun := c.param
  source := Subtype.val ⁻¹' c.V
  target := c.U
  map_source' := fun {x} hx => (c.section_on ⟨x.property,hx⟩).1
  map_target' := fun {p} hp => by
    change (c.param p).val ∈ c.V
    rw [c.param_val hp]
    exact (c.geom_mem hp).2
  left_inv' := fun {x} hx => by
    obtain ⟨hp,he⟩ := c.section_on ⟨x.property,hx⟩
    exact Subtype.ext ((c.param_val hp).trans he)
  right_inv' := fun {p} hp => by
    rw [c.param_val hp]
    exact c.left p hp
  open_source := c.openV.preimage continuous_subtype_val
  open_target := c.lift.1
  continuousOn_toFun := c.continuousCoord.comp continuous_subtype_val.continuousOn
    (by intro x hx; exact ⟨x.property,hx⟩)
  continuousOn_invFun := c.continuous_param

/-- The registered continuous chart inverses have real smooth transition maps. -/
theorem transition (c b : Data d X) :
    ContDiffOn ℝ ∞ (c.chart.symm.trans b.chart) (c.chart.symm.trans b.chart).source := by
  let e := c.chart.symm.trans b.chart
  have local_eq (t : HChartSpace d) (ht : t ∈ e.source) : b.geom (e t) = c.geom t := by
    have hdom : t ∈ c.U := ht.1
    have hV : (c.param t).val ∈ b.V := ht.2
    exact (b.section_on ⟨(c.param t).property,hV⟩).2.trans (c.param_val hdom)
  intro p hp
  have hc : p ∈ c.U := hp.1
  have hb : e p ∈ b.U := b.chart.map_source hp.2
  have hs := e.open_source.mem_nhds hp
  have germ : b.geom ∘ e =ᶠ[𝓝 p] c.geom := by
    filter_upwards [hs] with t ht
    exact local_eq t ht
  have hG := ((W863HolomorphicCharts.projected c.lift) p hc).contDiffAt (c.lift.1.mem_nhds hc)
  exact (W863HolomorphicCharts.lifted b.lift hb hG (e.continuousOn.continuousAt hs)
    germ (b.injective _ hb)).contDiffWithinAt

end Data

theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩

noncomputable def chosen (hX : SmoothProj n d X) (x : X) : Data d X :=
  Classical.choose (exists_center hX x)

theorem chosen_center (hX : SmoothProj n d X) (x : X) : (chosen hX x).base = x :=
  Classical.choose_spec (exists_center hX x)

/-- A concrete charted space on the original topology of X. -/
noncomputable abbrev charted (hX : SmoothProj n d X) : ChartedSpace (HChartSpace d) X where
  atlas := range (Data.chart (d := d) (X := X))
  chartAt x := (chosen hX x).chart
  mem_chart_source x := by
    change x.val ∈ (chosen hX x).V
    simpa only [chosen_center] using (chosen hX x).base_mem
  chart_mem_atlas x := ⟨chosen hX x,rfl⟩

/-- The chosen atlas is a real C∞ manifold modeled on the standard real
normed space underlying the d-fold product of complex lines. -/
theorem manifold (hX : SmoothProj n d X) :
    letI := charted hX
    IsManifold 𝓘(ℝ, HChartSpace d) ∞ X := by
  let := charted hX
  apply isManifold_of_contDiffOn
  intro e e' hc hb
  change e ∈ range (Data.chart (d := d) (X := X)) at hc
  change e' ∈ range (Data.chart (d := d) (X := X)) at hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨b,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ, id_eq] using c.transition b

theorem model_finrank (d : ℕ) : Module.finrank ℝ (HChartSpace d) = d * 2 := by
  change Module.finrank ℝ (Fin d → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, smul_eq_mul]

end W863ProjectiveAtlas
