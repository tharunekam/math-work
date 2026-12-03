import TraceAxisField

namespace MidpointRigidity.TraceAxis

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The continuous linear dependence of a fixed tensor entry on its axis. -/
noncomputable def axisEntry (u v : V) : V →L[ℝ] V :=
  (innerSL ℝ u).smulRight v + (innerSL ℝ v).smulRight u +
    ⟪u, v⟫_ℝ • ContinuousLinearMap.id ℝ V

theorem axisEntry_apply (u v b : V) : axisEntry u v b = axisTensor b u v := by
  simp [axisEntry, axisTensor, innerSL_apply_apply, real_inner_comm]

theorem fderiv_axis_entry {a : V → V} {x : V} (ha : DifferentiableAt ℝ a x)
    (u v w : V) :
    fderiv ℝ (fun z => axisTensor (a z) u v) x w = axisTensor (fderiv ℝ a x w) u v := by
  have e := ((axisEntry u v).hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => axisEntry u v (a z)) x =
    (axisEntry u v).comp (fderiv ℝ a x) at e
  simpa only [axisEntry_apply, ContinuousLinearMap.comp_apply]
    using congrArg (fun L : V →L[ℝ] V => L w) e

/-- The combination of tensor values and directional derivatives in
Nielsen–Okamura equation (9.2). -/
noncomputable def fieldQuartic (K : V → V → V → V) (x h : V) : V :=
  let B (w u v : V) := fderiv ℝ (fun z => K z u v) x w
  (2 : ℝ) • K x h (B h h h) + (5 : ℝ) • B (K x h h) h h -
    (4 : ℝ) • B h h (K x h h)

/-- The quartic of an axis tensor field equals the explicit pointwise polynomial. -/
theorem fieldQuartic_axis {a : V → V} {x : V} (ha : DifferentiableAt ℝ a x) (h : V) :
    fieldQuartic (fun z => axisTensor (a z)) x h = obstruction (a x) (fderiv ℝ a x) h := by
  simpa only [fieldQuartic, fderiv_axis_entry ha] using obstruction_expansion (a x) (fderiv ℝ a x) h

/-- Constancy of the full axis tensor field from the directional-derivative
quartic on a connected open set. -/
theorem axis_tensor_const_of_fieldQuartic {Ω : Set V} {a : V → V}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (ha : ContDiffOn ℝ 2 a Ω)
    (vanish : ∀ x ∈ Ω, ∀ h, fieldQuartic (fun z => axisTensor (a z)) x h = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, axisTensor (a x) = axisTensor (a y) := by
  have vanishes (x : V) (hx : x ∈ Ω) (h : V) : obstruction (a x) (fderiv ℝ a x) h = 0 := by
    have hda := ((ha x hx).contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
    rw [← fieldQuartic_axis hda h]
    exact vanish x hx h
  intro x hx y hy
  rw [axis_field_const_of_vanishing ho hc ha vanishes x hx y hy]

end MidpointRigidity.TraceAxis
