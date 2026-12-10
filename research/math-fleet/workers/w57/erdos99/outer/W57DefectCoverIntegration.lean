import W57DefectCoverOptimizer
import W57DenominatorMatchingFourteen
import W57QuantizedOptimizerFourteen

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.DefectCoverOptimizer

/-- Direct original-optimizer interface for the six-site defect-cover bound.
No common denominator or lattice phase is required: it is enough that all short
pairs outside the exceptional set are exact unit pairs. -/
theorem optimizer_exact_of_short_unit_off_cover {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (B : Finset ℝ²) (hbad : 6 * B.card ≤ n)
    (hunit : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a ∉ B → b ∉ B →
      dist a b ≤ 1 + 8 / diam (A : Set ℝ²) → dist a b = 1) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  obtain ⟨a, ha, _, _, _⟩ := hA.2
  have hρ := W57.NearUnitLens.optimizer_disk_density hcard hA hmin
  rw [← hcard] at hρ
  exact plane_exact_of_cover A B ⟨a, ha⟩
    (W57.NearUnitTriangles.diameter_ge_160_of_card hn hcard hA) hA.1
    (fun _ hp _ hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hρ
    (by simpa only [hcard] using hbad) hunit

#print axioms optimizer_exact_of_short_unit_off_cover

end W57.DefectCoverOptimizer
