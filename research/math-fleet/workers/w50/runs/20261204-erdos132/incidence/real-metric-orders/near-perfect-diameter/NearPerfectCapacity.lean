import Mathlib
import Mathlib.Geometry.Euclidean.Sphere.Basic

noncomputable section
namespace Erdos132.NearPerfectGeometry
open Finset EuclideanGeometry
open scoped Classical BigOperators
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Actual circle intersections bound each squared-radius fiber, for any real label. -/
theorem circle_fiber_le_two (T : Finset Plane) (O V : Plane) (R d : ℝ) (ne : V ≠ O)
    (circle : ∀ x ∈ T, dist x O = R) :
    (T.filter (fun x => dist x V^2=d)).card ≤ 2 := by
  classical
  let C : Sphere Plane := ⟨O,R⟩
  let D : Sphere Plane := ⟨V,Real.sqrt d⟩
  have cd : C ≠ D := fun eq => ne (congrArg Sphere.center eq).symm
  let F := T.filter (fun x => dist x V^2=d)
  change F.card ≤ 2
  by_cases small : F.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have both {x : Plane} (hx : x ∈ F) : x ∈ C ∧ x ∈ D := by
    obtain ⟨xt,xd⟩ := Finset.mem_filter.mp hx
    refine ⟨circle x xt,?_⟩
    change dist x V = Real.sqrt d
    rw [← xd,Real.sqrt_sq dist_nonneg]
  apply (Finset.card_le_card (t := {p,q}) ?_).trans Finset.card_le_two
  intro y hy
  have rank : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two rank cd pq
      (both hp).1 (both hq).1 (both hy).1 (both hp).2 (both hq).2 (both hy).2)

theorem circle_palette_capacity (T : Finset Plane) (O V : Plane) (R : ℝ) (hue : Finset ℝ)
    (ne : V ≠ O) (circle : ∀ x ∈ T, dist x O = R) (allowed : ∀ x ∈ T, dist x V^2 ∈ hue) :
    T.card ≤ 2*hue.card := by
  classical
  calc
    _ = ∑ c ∈ hue, (T.filter (fun x => dist x V^2=c)).card := Finset.card_eq_sum_card_fiberwise allowed
    _ ≤ ∑ _c ∈ hue, 2 := Finset.sum_le_sum (fun c _ => circle_fiber_le_two T O V R c ne circle)
    _ = _ := by simp [Nat.mul_comm]

end Erdos132.NearPerfectGeometry
#print axioms Erdos132.NearPerfectGeometry.circle_fiber_le_two
#print axioms Erdos132.NearPerfectGeometry.circle_palette_capacity
