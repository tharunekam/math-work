import Mathlib

namespace Erdos132.RobustPencilIncidence
open Finset
open scoped Classical

/-- The vertex predicate used by canonical convex peeling gives exactly the
strict supporting linear functional needed for a one-pencil lens. -/
theorem exposed_of_peel_vertex (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o∈Q)
    (vertex : o∉convexHull ℝ (↑(Q.erase o) : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsExposed ℝ (↑Q : Set (EuclideanSpace ℝ (Fin 2))) {o} := by
  classical
  obtain ⟨f,u,lower,upper⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Q.erase o).finite_toSet.isClosed_convexHull ℝ) vertex
  have strict (x : EuclideanSpace ℝ (Fin 2)) (hx : x∈Q) (different : x≠o) : f x<f o := by
    have he : x∈Q.erase o := mem_erase.mpr ⟨different,hx⟩
    exact (lower x ((subset_convexHull ℝ _) he)).trans upper
  intro _
  refine ⟨f,?_⟩
  ext z
  change z=o ↔ z∈Q ∧ ∀w∈Q, f w≤f z
  constructor
  · rintro rfl
    refine ⟨ho,?_⟩
    intro w hw
    by_cases same : w=o
    · exact (congrArg f same).le
    · exact (strict w hw same).le
  · rintro ⟨hz,hmax⟩
    by_contra ne
    exact (not_lt_of_ge (hmax o ho)) (strict z hz ne)

end Erdos132.RobustPencilIncidence
#print axioms Erdos132.RobustPencilIncidence.exposed_of_peel_vertex
