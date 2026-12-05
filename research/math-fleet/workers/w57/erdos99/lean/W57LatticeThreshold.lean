import W57LatticeTriangles
import Reduction.DensityBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! A lower bound for the number of exact off-lattice sites of any large
triangle-free diameter minimizer, for every placement of the unit triangular
lattice. The density estimate is Stewart's in the pinned Euclidean transfer. -/

open Set Metric EuclideanGeometry

namespace W57.LatticeThreshold

/-- The leading coefficient in the planar diameter packing estimate. -/
noncomputable abbrev κ : ℝ := Real.pi / (2 * Real.sqrt 3)

private theorem kappa_pos : 0 < κ := by unfold κ; positivity

/-- Rational upper estimate used for the finite cutoffs. -/
theorem kappa_le : κ ≤ 0.907 := by
  have hs : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mpr
  linarith [Real.pi_lt_d4]

/-- This estimate only needs a separated finite completion of the indicated
size and diameter. It also applies to completions assembled from several
orientations. -/
theorem bound_from_completion {A B : Finset ℝ²} {m : ℕ}
    (hcard : 3 * m ≤ 2 * B.card)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hdiam : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²) + 2) :
    3 * (m : ℝ) ≤ 2 * κ * (diam (A : Set ℝ²) + 4) ^ 2 := by
  have hc : 3 * (m : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hcard
  have hp : (B.card : ℝ) ≤ κ * (diam (B : Set ℝ²) + 2) ^ 2 :=
    E99.DensityBound.card_le_density_mul_sq B hsep
  have hsq : (diam (B : Set ℝ²) + 2) ^ 2 ≤ (diam (A : Set ℝ²) + 4) ^ 2 := by
    have hb : 0 ≤ diam (B : Set ℝ²) := diam_nonneg
    have ha : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
    apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
    linarith only [hdiam]
  have hmul := mul_le_mul_of_nonneg_left hsq kappa_pos.le
  linarith

/-- An exact lattice subset of a triangle-free finite set occupies at most
two thirds of the thickened density bound, independently of lattice placement. -/
theorem lattice_sites_bound {A X : Finset ℝ²} (hXA : X ⊆ A) (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ X, ∃ z : W57.Lattice.Index, p = f (W57.Lattice.point z))
    (hfree : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r) :
    3 * (X.card : ℝ) ≤ 2 * κ * (diam (A : Set ℝ²) + 4) ^ 2 := by
  have hsubfree : ¬ ∃ p ∈ X, ∃ q ∈ X, ∃ r ∈ X,
      dist p q = 1 ∧ dist p r = 1 ∧ dist q r = 1 := by
    rintro ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩
    exact hfree ⟨p,hXA hp,q,hXA hq,r,hXA hr,hpq,hqr,hpr⟩
  obtain ⟨B, _, hc, hs, hd⟩ :=
    W57.LatticeTriangles.geometric_completion f hX hsubfree
  have hmono : diam (X : Set ℝ²) ≤ diam (A : Set ℝ²) :=
    diam_mono (by exact fun _ h => hXA h) A.finite_toSet.isBounded
  exact bound_from_completion hc hs (hd.trans (add_le_add_right hmono 2))

/-- A finite-residue lattice competitor yields the global optimizer count,
including its additive one. -/
theorem minimum_count {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    κ * diam (A : Set ℝ²) ^ 2 + 1 ≤ (A.card : ℝ) := by
  obtain ⟨p, hp, _⟩ := hA.2
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p,hp⟩
  let t : ℝ := 2 * Real.sqrt 3 / Real.pi * ((A.card - 1 : ℕ) : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hd : diam (A : Set ℝ²) ≤ Real.sqrt t :=
    W57.Lattice.minimum_diameter_le hA hmin
  have hsq := (sq_le_sq₀ diam_nonneg (Real.sqrt_nonneg t)).mpr hd
  rw [Real.sq_sqrt ht] at hsq
  have hc : κ * diam (A : Set ℝ²) ^ 2 ≤ ((A.card - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ κ * t := mul_le_mul_of_nonneg_left hsq kappa_pos.le
      _ = _ := by
        dsimp [κ, t]
        field_simp [Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))] <;> ring
  rw [Nat.cast_sub hpos, Nat.cast_one] at hc
  linarith

/-- For any placement of the triangular lattice the maximum proportion of its
sites in a triangle-free optimizer is two thirds plus an explicit boundary
term. -/
theorem lattice_sites_fraction {A X : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hXA : X ⊆ A) (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ X, ∃ z : W57.Lattice.Index, p = f (W57.Lattice.point z))
    (hfree : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r) :
    3 * (X.card : ℝ) ≤ 2 * ((A.card : ℝ) - 1) +
      16 * κ * diam (A : Set ℝ²) + 32 * κ := by
  have hb := lattice_sites_bound hXA f hX hfree
  have hc := minimum_count hA hmin
  nlinarith only [hb, hc]

/-- The canonical Erdős 99 conclusion for every globally optimal configuration
of at least 283 points contained in a single isometric copy of the unit
triangular lattice. -/
theorem large_lattice_optimizer_has_triangle {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hn : 283 ≤ A.card) (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ A, ∃ z : W57.Lattice.Index, p = f (W57.Lattice.point z)) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r := by
  by_contra hfree
  let D := diam (A : Set ℝ²)
  have hD : 0 ≤ D := diam_nonneg
  have hn' : (283 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hc : κ * D ^ 2 + 1 ≤ (A.card : ℝ) := minimum_count hA hmin
  have hb : 3 * (A.card : ℝ) ≤ 2 * κ * (D + 4) ^ 2 :=
    lattice_sites_bound (show A ⊆ A from fun _ h => h) f hX hfree
  by_cases hd : D ≤ 17.63
  · have hgap : 0 ≤ κ * ((17.63 - D) * (D + 25.63)) :=
      mul_nonneg kappa_pos.le (mul_nonneg (sub_nonneg.mpr hd) (by linarith))
    nlinarith only [hn', hb, hgap, kappa_le]
  · have hgap : 0 ≤ κ * ((D - 17.63) * (D + 1.63)) :=
      mul_nonneg kappa_pos.le (mul_nonneg (by linarith) (by linarith))
    nlinarith only [hc, hb, hgap, kappa_le]

#print axioms kappa_le
#print axioms bound_from_completion
#print axioms lattice_sites_bound
#print axioms minimum_count
#print axioms lattice_sites_fraction
#print axioms large_lattice_optimizer_has_triangle

end W57.LatticeThreshold
