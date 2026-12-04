module

public import IncidenceBudget
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section
namespace Erdos132.CircleIncidence
open Finset EuclideanGeometry
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

@[expose] noncomputable def sitesOn (A : Finset Plane) (C : Sphere Plane) : Finset Plane :=
  A.filter fun x => x ∈ C

/-- Two distinct bundled circles share at most two sites; concentric circles
with different radii are also allowed. -/
theorem overlap_le_two (A : Finset Plane) {C D : Sphere Plane} (hne : C ≠ D) :
    (sitesOn A C ∩ sitesOn A D).card ≤ 2 := by
  classical
  let F := sitesOn A C ∩ sitesOn A D
  change F.card ≤ 2
  by_cases h : F.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have onBoth {p : Plane} (hp : p ∈ F) : p ∈ C ∧ p ∈ D := by
    obtain ⟨hC,hD⟩ := mem_inter.mp hp
    exact ⟨(mem_filter.mp hC).2,(mem_filter.mp hD).2⟩
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  apply (card_le_card (t := {p,q}) ?_).trans card_le_two
  intro y hy
  simpa only [mem_insert, mem_singleton] using
    (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hdim hne hpq
      (onBoth hp).1 (onBoth hq).1 (onBoth hy).1
      (onBoth hp).2 (onBoth hq).2 (onBoth hy).2)

/-- The planar point–circle incidence estimate applies to circles with
varying centers and radii, including concentric circles. -/
theorem total_incidence_le (A : Finset Plane) (circles : Finset (Sphere Plane)) :
    ∑ C ∈ circles, (sitesOn A C).card ≤ A.card + 2 * circles.card.choose 2 := by
  apply IncidenceBudget.sum_card_le_ambient_add_twice_choose A circles (sitesOn A)
  · exact fun _ _ => filter_subset _ _
  · exact fun _ _ _ _ h => overlap_le_two A h

/-- Indexed circle families need only be distinct on the finite index set. -/
theorem total_indexed_incidence_le {ι : Type*} (A : Finset Plane) (I : Finset ι)
    (C : ι → Sphere Plane) (distinct : Set.InjOn C (I : Set ι)) :
    ∑ i ∈ I, (sitesOn A (C i)).card ≤ A.card + 2 * I.card.choose 2 := by
  apply IncidenceBudget.sum_card_le_ambient_add_twice_choose A I (fun i => sitesOn A (C i))
  · exact fun _ _ => filter_subset _ _
  · exact fun _ hi _ hj hij => overlap_le_two A (fun h => hij (distinct hi hj h))

end Erdos132.CircleIncidence

#print axioms Erdos132.CircleIncidence.overlap_le_two
#print axioms Erdos132.CircleIncidence.total_incidence_le
#print axioms Erdos132.CircleIncidence.total_indexed_incidence_le
