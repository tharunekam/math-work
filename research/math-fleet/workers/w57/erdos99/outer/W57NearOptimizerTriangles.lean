import W57NearUnitTriangles
import W57OptimizerDiskDensity

open Metric Set EuclideanGeometry
namespace W57.NearUnitTriangles

/-- Every canonical optimizer of diameter at least 160 contains more than one
pairwise vertex-disjoint triangle per nineteen sites, with every side between one and
one plus eight divided by its diameter. -/
theorem optimizer_many_near_unit_triangles {n : ℕ} {A : Finset ℝ²}
    (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hD : 160 ≤ diam (A : Set ℝ²)) :
    ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ T.card = 3 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist a b ∈ Set.Icc 1 (1+8/diam (A : Set ℝ²))) ∧
      n < 19*ts.length := by
  obtain ⟨a,ha,_,_,_⟩ := hA.2
  have hρ := W57.NearUnitLens.optimizer_disk_density hcard hA hmin
  rw [← hcard] at hρ ⊢
  exact plane_many_sides A ⟨a,ha⟩ hD hA.1
    (fun _ hp _ hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hρ

#print axioms optimizer_many_near_unit_triangles

end W57.NearUnitTriangles
