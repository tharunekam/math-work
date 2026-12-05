module

public import CircleIncidence
public import Mathlib.Topology.MetricSpace.Bounded

public section
namespace Erdos132.TemplateCircleBound

open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical

/-- A subset of three or more sites is the full incidence set of at most one
circle. Subsets with fewer sites, and subsets having no circle, contribute zero. -/
private noncomputable def radiusBound (B T : Finset Plane) : ℝ :=
  if h : 2 < T.card ∧ ∃ C : Sphere Plane, sitesOn B C = T then
    max 0 (Classical.choose h.2).radius
  else 0

private theorem radiusBound_nonneg (B T : Finset Plane) : 0 ≤ radiusBound B T := by
  unfold radiusBound
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- One finite threshold controls the diameter and all circles containing
at least three sites of a fixed planar template. -/
noncomputable def height (B : Finset Plane) : ℝ :=
  max (Metric.diam (B : Set Plane)) (∑ T ∈ B.powerset, radiusBound B T)

theorem diameter_le_height (B : Finset Plane) : Metric.diam (B : Set Plane) ≤ height B :=
  le_max_left _ _

theorem radius_le_height (B : Finset Plane) (C : Sphere Plane) (many : 2 < (sitesOn B C).card) :
    C.radius ≤ height B := by
  classical
  let T := sitesOn B C
  have feasible : 2 < T.card ∧ ∃ D : Sphere Plane, sitesOn B D = T :=
    ⟨many, C, rfl⟩
  have same : Classical.choose feasible.2 = C := by
    by_contra distinct
    have bound := overlap_le_two B distinct
    have support : sitesOn B (Classical.choose feasible.2) = sitesOn B C :=
      Classical.choose_spec feasible.2
    rw [support, Finset.inter_self] at bound
    exact (not_lt_of_ge bound) many
  have own : C.radius ≤ radiusBound B T := by
    rw [radiusBound, dif_pos feasible, same]
    exact le_max_right _ _
  have member : T ∈ B.powerset := mem_powerset.mpr (filter_subset _ _)
  have summand : radiusBound B T ≤ ∑ S ∈ B.powerset, radiusBound B S :=
    single_le_sum (fun S _ => radiusBound_nonneg B S) member
  exact own.trans (summand.trans (le_max_right _ _))

theorem sites_le_two (B : Finset Plane) (C : Sphere Plane) (large : height B < C.radius) :
    (sitesOn B C).card ≤ 2 := by
  exact le_of_not_gt (fun many => (not_le_of_gt large) (radius_le_height B C many))

theorem filter_dist_le_two (B : Finset Plane) (center : Plane) (r : ℝ)
    (large : height B < r) : (B.filter (fun x => dist center x = r)).card ≤ 2 := by
  simpa only [sitesOn, EuclideanGeometry.mem_sphere'] using
    sites_le_two B (⟨center, r⟩ : Sphere Plane) large

theorem exists_threshold (B : Finset Plane) :
    ∃ H : ℝ, Metric.diam (B : Set Plane) ≤ H ∧
      ∀ (center : Plane) (r : ℝ), H < r → (B.filter (fun x => dist center x = r)).card ≤ 2 :=
  ⟨height B, diameter_le_height B, filter_dist_le_two B⟩

end Erdos132.TemplateCircleBound

#print axioms Erdos132.TemplateCircleBound.diameter_le_height
#print axioms Erdos132.TemplateCircleBound.radius_le_height
#print axioms Erdos132.TemplateCircleBound.sites_le_two
#print axioms Erdos132.TemplateCircleBound.filter_dist_le_two
#print axioms Erdos132.TemplateCircleBound.exists_threshold
