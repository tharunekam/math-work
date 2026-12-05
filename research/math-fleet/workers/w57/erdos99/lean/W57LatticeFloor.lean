import W57LatticeDiscrete

open Set Metric EuclideanGeometry
open OMA.R_Erdos99_erdos_99_R2

namespace W57.Lattice

/-- At the continuous endpoint there is an actual fixed-lattice competitor.
Its squared diameter is an integer represented by the triangular norm form. -/
theorem exists_integral_competitor (n : ℕ) (hn : 0 < n) :
    ∃ Z : Finset Index, Z.card = n ∧ ∃ m : ℕ, ∃ u v : ℤ,
      (m : ℤ) = u ^ 2 + u * v + v ^ 2 ∧
      diam ((Z.image point : Finset ℝ²) : Set ℝ²) ^ 2 = (m : ℝ) ∧
      m ≤ ⌊2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)⌋₊ := by
  classical
  let X := 2 * Real.sqrt 3 / Real.pi * ((n - 1 : ℕ) : ℝ)
  let M := ⌊X⌋₊
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hXlt : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have hroot : Real.sqrt X < Real.sqrt ((M : ℝ) + 1) := Real.sqrt_lt_sqrt hX hXlt
  obtain ⟨Z, hcard, hwidth⟩ := fixed_lattice_approx n hn _ hroot
  let B : Finset ℝ² := Z.image point
  have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, q, hq, hd⟩ := exists_dist_eq_diam B (hZne.image point)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have hq0r : (0 : ℝ) ≤ (quad z w : ℝ) := by rw [← dist_point_sq]; positivity
  have hq0 : 0 ≤ quad z w := by exact_mod_cast hq0r
  let m := (quad z w).toNat
  have hm : (m : ℤ) = quad z w := Int.toNat_of_nonneg hq0
  have hmr : (m : ℝ) = (quad z w : ℝ) := by exact_mod_cast hm
  have hs : diam (B : Set ℝ²) ^ 2 = (m : ℝ) := by
    rw [← hd, dist_point_sq, hmr]
  have hlt := hwidth z hz w hw
  have hn0 : 0 ≤ dist (point z) (point w) := dist_nonneg
  have hr := Real.sq_sqrt (show 0 ≤ (M : ℝ) + 1 by positivity)
  have hltSq : (dist (point z) (point w)) ^ 2 < (M : ℝ) + 1 := by
    calc (dist (point z) (point w)) ^ 2 < Real.sqrt ((M : ℝ) + 1) ^ 2 :=
          (sq_lt_sq₀ hn0 (Real.sqrt_nonneg _)).mpr hlt
      _ = _ := hr
  have hmLt : (m : ℝ) < ((M + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, ← hs, ← hd]
    exact hltSq
  have hmLtNat : m < M + 1 := by exact_mod_cast hmLt
  exact ⟨Z, hcard, m, z.1 - w.1, z.2 - w.2, hm, hs, Nat.le_of_lt_succ hmLtNat⟩

/-- Every equal-cardinality fixed triangular lattice configuration is a
unit-separated comparison for the actual diameter minimizer. -/
theorem minimum_le_lattice_diameter {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (Z : Finset Index) (hcard : Z.card = A.card) :
    diam (A : Set ℝ²) ≤ diam ((Z.image point : Finset ℝ²) : Set ℝ²) := by
  classical
  let B := Z.image point
  let e : ↥A ≃ ↥Z := Finset.equivOfCardEq hcard.symm
  let f (p : ℝ²) : ℝ² := if hp : p ∈ A then point (e ⟨p, hp⟩).val else 0
  by_contra! hlt
  apply no_separated_improvement hA hmin f
  · intro p hp q hq hne
    simp only [f, dif_pos hp, dif_pos hq]
    apply unit_separated
    intro he
    exact hne (congrArg Subtype.val (e.injective (Subtype.ext he)))
  · intro p hp q hq
    simp only [f, dif_pos hp, dif_pos hq]
    apply lt_of_le_of_lt _ hlt
    exact dist_le_diam_of_mem B.finite_toSet.isBounded
      (Finset.mem_image_of_mem point (e ⟨p, hp⟩).property)
      (Finset.mem_image_of_mem point (e ⟨q, hq⟩).property)

/-- The squared diameter of a globally minimizing configuration lies below
a represented triangular-lattice norm in the integer interval [0, floor X]. -/
theorem minimum_diameter_sq_le_represented {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ m : ℕ, ∃ u v : ℤ, (m : ℤ) = u ^ 2 + u * v + v ^ 2 ∧
      diam (A : Set ℝ²) ^ 2 ≤ (m : ℝ) ∧
      m ≤ ⌊2 * Real.sqrt 3 / Real.pi * ((A.card - 1 : ℕ) : ℝ)⌋₊ := by
  obtain ⟨p, hp, _⟩ := hA.2
  obtain ⟨Z, hcard, m, u, v, huv, hs, hm⟩ :=
    exists_integral_competitor A.card (Finset.card_pos.mpr ⟨p, hp⟩)
  refine ⟨m,u,v,huv,?_,hm⟩
  rw [← hs]
  exact (sq_le_sq₀ diam_nonneg diam_nonneg).mpr (minimum_le_lattice_diameter hA hmin Z hcard)

#print axioms exists_integral_competitor
#print axioms minimum_le_lattice_diameter
#print axioms minimum_diameter_sq_le_represented
end W57.Lattice
