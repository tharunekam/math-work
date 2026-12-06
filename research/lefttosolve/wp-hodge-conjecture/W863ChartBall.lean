import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Coordinate balls in a registered chart. A relative neighborhood of a
point always contains a whole chart ball about that point. Chains in one
such patch can be moved into its actual convex parameter ball and back. -/

namespace W863ChartBall

open Set Filter Metric
open scoped Topology

variable {P E : Type*} [TopologicalSpace E]

/-- The two continuous maps associated to a chart restricted to any subset of
its parameter domain. Both functions agree on the nose with the raw chart. -/
theorem restricted_maps [TopologicalSpace P] {U B : Set P} {f : P → E} {h : E → P} (sub : B ⊆ U)
    (cf : ContinuousOn f U) (ch : ContinuousOn h (f '' U))
    (left : ∀ p ∈ U, h (f p) = p) :
    ∃ (coord : C(f '' B, B)) (param : C(B, f '' B)),
      (∀ x, (coord x : P) = h x) ∧ (∀ u, (param u : E) = f u) ∧
      Function.LeftInverse param coord := by
  have qmem (x : f '' B) : h x ∈ B := by
    obtain ⟨p, hp, eqn⟩ := x.property
    rw [← eqn, left p (sub hp)]
    exact hp
  have pmem (p : B) : f p ∈ f '' B := ⟨p.val, p.property, rfl⟩
  let coord : C(f '' B, B) :=
    ⟨fun x => ⟨h x, qmem x⟩,
      (ch.comp_continuous continuous_subtype_val (fun x => image_mono sub x.property)).subtype_mk qmem⟩
  let param : C(B, f '' B) :=
    ⟨fun p => ⟨f p, pmem p⟩,
      (cf.comp_continuous continuous_subtype_val (fun p => sub p.property)).subtype_mk pmem⟩
  refine ⟨coord, param, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x
  apply Subtype.ext
  change f (h x.val) = x.val
  obtain ⟨p, hp, eqn⟩ := x.property
  rw [← eqn, left p (sub hp)]

/-- Choose a chart ball strictly inside an arbitrary relative neighborhood.
The result includes an ambient relative-neighborhood witness for its image. -/
theorem choose_ball [PseudoMetricSpace P] {X V : Set E} {U : Set P} {f : P → E} {h : E → P}
    (openU : IsOpen U) (openV : IsOpen V) (cf : ContinuousOn f U)
    (image_eq : f '' U = X ∩ V) (ch : ContinuousOn h (X ∩ V))
    (left : ∀ p ∈ U, h (f p) = p) {x : E} (hx : x ∈ X ∩ V)
    {N : Set E} (hN : N ∈ 𝓝[X] x) :
    ∃ (p : P) (r : ℝ), 0 < r ∧ ball p r ⊆ U ∧ f '' ball p r ∈ 𝓝[X] x ∧
      f '' ball p r ⊆ X ∩ N := by
  have hxi : x ∈ f '' U := image_eq.symm ▸ hx
  obtain ⟨p, hp, hpx⟩ := hxi
  have cfp := (cf p hp).continuousAt (openU.mem_nhds hp)
  have near : ∀ᶠ u in 𝓝 p, f u ∈ X := by
    filter_upwards [openU.mem_nhds hp] with u hu
    exact (image_eq ▸ (show f u ∈ f '' U from ⟨u, hu, rfl⟩)).1
  have maps : Tendsto f (𝓝 p) (𝓝[X] x) := by
    rw [← hpx]
    exact tendsto_nhdsWithin_iff.mpr ⟨cfp, near⟩
  obtain ⟨r, hr, ball_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (openU.mem_nhds hp) (maps hN))
  have sub : ball p r ⊆ U := fun u hu => (ball_sub hu).1
  have patch : X ∩ V ∈ 𝓝[X] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (openV.mem_nhds hx.2))
  have chx : ContinuousWithinAt h X x := (ch x hx).mono_of_mem_nhdsWithin patch
  have hxp : h x = p := hpx ▸ left p hp
  have center : ball p r ∈ 𝓝 (h x) := by
    rw [hxp]
    exact ball_mem_nhds p hr
  refine ⟨p, r, hr, sub, ?_, ?_⟩
  · filter_upwards [patch, chx.tendsto center] with y hy hby
    have hyi : y ∈ f '' U := image_eq.symm ▸ hy
    obtain ⟨u, hu, huy⟩ := hyi
    refine ⟨u, ?_, huy⟩
    change h y ∈ ball p r at hby
    rwa [← huy, left u hu] at hby
  · rintro _ ⟨u, hu, rfl⟩
    have hy : f u ∈ f '' U := ⟨u, sub hu, rfl⟩
    exact ⟨(image_eq ▸ hy).1, (ball_sub hu).2⟩

end W863ChartBall
