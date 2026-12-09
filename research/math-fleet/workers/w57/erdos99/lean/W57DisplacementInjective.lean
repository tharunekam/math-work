import SkeletonChain.ContactMinimal

open Set Metric EuclideanGeometry
open scoped Classical InnerProductSpace

namespace W57.DiameterVectors

/-- A point of a closed Euclidean ball cannot be the midpoint of a
nonconstant chord when it already lies on the boundary of that ball. -/
theorem opposite_shifts_eq_zero (u t : ℝ²)
    (hplus : ‖u + t‖ ≤ ‖u‖) (hminus : ‖u - t‖ ≤ ‖u‖) : t = 0 := by
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hplus
  have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hminus
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  have ht : ‖t‖ = 0 := by nlinarith [norm_nonneg t]
  exact norm_eq_zero.mp ht

/-- An oriented diameter displacement determines both endpoints, even if
the rest of the point set is arbitrary. -/
theorem endpoints_eq_of_displacement_eq {A : Finset ℝ²} {p q r s : ℝ²}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (hd : dist p q = diam (A : Set ℝ²)) (he : p - q = r - s) :
    p = r ∧ q = s := by
  have hps : dist p s ≤ dist p q := by
    rw [hd]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hs
  have hrq : dist r q ≤ dist p q := by
    rw [hd]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hr hq
  have hplus : ‖(p - q) + (q - s)‖ ≤ ‖p - q‖ := by
    rw [show (p - q) + (q - s) = p - s by abel]
    simpa only [dist_eq_norm] using hps
  have hv : (p - q) - (q - s) = r - q := by rw [he]; abel
  have hminus : ‖(p - q) - (q - s)‖ ≤ ‖p - q‖ := by
    rw [hv]
    simpa only [dist_eq_norm] using hrq
  have hqs : q = s := sub_eq_zero.mp (opposite_shifts_eq_zero _ _ hplus hminus)
  refine ⟨?_, hqs⟩
  calc
    p = (p - q) + q := by abel
    _ = (r - s) + s := by rw [he, hqs]
    _ = r := by abel

#print axioms endpoints_eq_of_displacement_eq

end W57.DiameterVectors
