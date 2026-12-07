import CircleIncidence

namespace Erdos132.ElevenHeavyCenters
open Finset EuclideanGeometry Erdos132.CircleIncidence
open scoped Classical

/-- Four distinct circles with at least six sites of an eleven-site ambient
set each would have at least 24 incidences, while two-circle overlap gives 23. -/
theorem bound (A U : Finset Plane) (size : A.card≤11) (radius : Plane → ℝ)
    (large : ∀ u∈U, 6≤(A.filter fun z => dist u z=radius u).card) : U.card≤3 := by
  classical
  by_contra! more
  obtain ⟨V,sub,four⟩ := exists_subset_card_eq (show 4≤U.card by omega)
  let C (u : Plane) : Sphere Plane := ⟨u,radius u⟩
  have inj : Set.InjOn C (V : Set Plane) := by
    intro x hx y hy eq
    exact congrArg Sphere.center eq
  have upper := total_indexed_incidence_le A V C inj
  have each (i : Plane) (hi : i∈V) : 6≤(sitesOn A (C i)).card := by
    simpa only [sitesOn,mem_sphere',C] using large i (sub hi)
  have lower := Finset.sum_le_sum each
  have lower' : 24≤∑ i∈V, (sitesOn A (C i)).card := by simpa [four] using lower
  rw [four] at upper
  have six : Nat.choose 4 2=6 := by decide
  omega

/-- A site's radius can be chosen independently. -/
theorem heavy_card (A : Finset Plane) (size : A.card≤11) :
    (A.filter fun u => ∃ r : ℝ, 6≤(A.filter fun z => dist u z=r).card).card≤3 := by
  classical
  let heavy (u : Plane) := ∃ r : ℝ, 6≤(A.filter fun z => dist u z=r).card
  let t (u : Plane) : ℝ := if h : heavy u then h.choose else 0
  apply bound A (A.filter heavy) size t
  intro u hu
  have h : heavy u := (mem_filter.mp hu).2
  simpa only [t,dif_pos h] using h.choose_spec
end Erdos132.ElevenHeavyCenters

#print axioms Erdos132.ElevenHeavyCenters.bound
#print axioms Erdos132.ElevenHeavyCenters.heavy_card
