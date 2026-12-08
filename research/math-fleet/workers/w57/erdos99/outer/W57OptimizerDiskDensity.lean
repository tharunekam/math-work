import W57LatticeThreshold

/-! The triangular-lattice comparison for the canonical Erdős 99 minimizer,
in the area normalization used by the short-edge bound. -/

open Set Metric EuclideanGeometry

namespace W57.NearUnitLens

/-- The finite triangular-lattice competitor saves a full fundamental cell. -/
theorem optimizer_disk_density_with_margin {n : ℕ} {A : Finset ℝ²}
    (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A) :
    Real.pi * diam (A : Set ℝ²) ^ 2 + 2 * Real.sqrt 3 ≤ 2 * Real.sqrt 3 * (n : ℝ) := by
  have hmin' : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A := by
    rwa [hcard]
  have hc := W57.LatticeThreshold.minimum_count hA hmin'
  change Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2 + 1 ≤ (A.card : ℝ) at hc
  rw [hcard] at hc
  have hd : Real.pi * diam (A : Set ℝ²) ^ 2 / (2 * Real.sqrt 3) ≤ (n : ℝ) - 1 := by
    calc
      _ = Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2 := by ring
      _ ≤ _ := by linarith only [hc]
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)).mp hd
  linarith only [h]

/-- The density hypothesis of the short-edge bound holds for every canonical
diameter minimizer, including those with unit triangles. -/
theorem optimizer_disk_density {n : ℕ} {A : Finset ℝ²}
    (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A) :
    Real.pi * diam (A : Set ℝ²) ^ 2 ≤ 2 * Real.sqrt 3 * (n : ℝ) := by
  linarith only [optimizer_disk_density_with_margin hcard hA hmin, Real.sqrt_nonneg 3]

end W57.NearUnitLens

#print axioms W57.NearUnitLens.optimizer_disk_density_with_margin
#print axioms W57.NearUnitLens.optimizer_disk_density
