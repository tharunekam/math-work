import W57Mesh
import W57LatticeThreshold

/-! Incidence with all six elementary triangular faces improves the one-lattice
intersection estimate. Increasingly fine interior mesh points give the area
comparison using only the finite separated-set density bound. -/

open Set Metric EuclideanGeometry
open W57.Lattice
open W57.LatticeThreshold (κ)

namespace W57.SectorThreshold

private theorem leading_coefficient (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ k : ℕ, 3 ≤ k →
      a * ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ b * ((k : ℝ) * w + 2) ^ 2) :
    a ≤ b * w ^ 2 := by
  by_contra! hlt
  have hg : 0 < a - b * w ^ 2 := sub_pos.mpr hlt
  let t := (3*a + 4*b*w + 4*b) / (a - b*w^2)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 : ℝ) t)
  have hk3 : (3 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkN : 3 < k := by exact_mod_cast hk3
  have ht : t < (k : ℝ) := (le_max_right _ _).trans_lt hk
  have hscale := (div_lt_iff₀ hg).mp ht
  have hquad := mul_lt_mul_of_pos_right hscale (by linarith : 0 < (k : ℝ))
  have hplus := mul_nonneg hb (show 0 ≤ (k : ℝ) - 1 by linarith)
  nlinarith only [hquad, hplus, ha, h k hkN.le]

/-- The mesh refinement of the occupied elementary triangles is sufficiently
dense to give the sharp boundary term D+2, measured in lattice units. -/
theorem index_sites_bound {X : Finset Index} {D : ℝ} (hD : 0 ≤ D)
    (hwidth : ∀ x ∈ X, ∀ y ∈ X, dist (point x) (point y) ≤ D)
    (hfree : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X,
      dist (point a) (point b) = 1 ∧ dist (point a) (point c) = 1 ∧
        dist (point b) (point c) = 1) :
    3 * (X.card : ℝ) ≤ 2 * κ * (D + 2) ^ 2 := by
  classical
  have hκ : 0 ≤ κ := by unfold W57.LatticeThreshold.κ; positivity
  apply leading_coefficient _ _ _ (by positivity) (by positivity)
  intro k hk
  obtain ⟨Q, hc, hnear⟩ := W57.Mesh.fine_completion X hfree k hk
  let B := Q.image point
  have hcard : B.card = Q.card := Finset.card_image_of_injective _ injective_point
  have hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q := by
    rintro p hp q hq hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    exact unit_separated x y (fun he => hne (congrArg point he))
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hdiam : diam (B : Set ℝ²) ≤ (k : ℝ) * (D + 2) := by
    apply diam_le_of_forall_dist_le (mul_nonneg hk0 (by linarith))
    intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x,hx,hax⟩ := hnear a ha
    obtain ⟨y,hy,hby⟩ := hnear b hb
    have hd : dist ((k : ℝ) • point x) ((k : ℝ) • point y) ≤ (k : ℝ) * D := by
      simpa only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
        using mul_le_mul_of_nonneg_left (hwidth x hx y hy) hk0
    rw [dist_comm (point b)] at hby
    linarith only [hax, hby, hd,
      dist_triangle (point a) ((k : ℝ) • point x) (point b),
      dist_triangle ((k : ℝ) • point x) ((k : ℝ) • point y) (point b)]
  have hbase : (B.card : ℝ) ≤ κ * (diam (B : Set ℝ²) + 2) ^ 2 :=
    E99.DensityBound.card_le_density_mul_sq _ hsep
  have hsq : (diam (B : Set ℝ²) + 2) ^ 2 ≤ ((k : ℝ) * (D + 2) + 2) ^ 2 := by
    have hd0 : 0 ≤ diam (B : Set ℝ²) := diam_nonneg
    apply (sq_le_sq₀ (by linarith) (by linarith)).mpr
    linarith only [hdiam]
  have hQ : (Q.card : ℝ) ≤ κ * ((k : ℝ) * (D + 2) + 2) ^ 2 := by
    rw [← hcard]
    exact hbase.trans (mul_le_mul_of_nonneg_left hsq hκ)
  have hmesh : 3 * (X.card : ℝ) * (((k-1 : ℕ) : ℝ) * ((k-2 : ℕ) : ℝ))
      ≤ 2 * (Q.card : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_one, Nat.cast_ofNat] at hmesh
  nlinarith only [hmesh, hQ]

/-- The upper bound applies to the sites on any translated, reflected, or
rotated unit triangular lattice, in every triangle-free finite configuration. -/
theorem lattice_sites_bound {A X : Finset ℝ²} (hXA : X ⊆ A) (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ X, ∃ z : Index, p = f (point z))
    (hfree : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r) :
    3 * (X.card : ℝ) ≤ 2 * κ * (diam (A : Set ℝ²) + 2) ^ 2 := by
  classical
  let g (z : Index) := f (point z)
  let pick (p : ↥X) := Classical.choose (hX p.val p.property)
  have hrep (p : ↥X) : p.val = g (pick p) := Classical.choose_spec (hX p.val p.property)
  let Z := (Finset.univ : Finset ↥X).image pick
  have hcard : Z.card = X.card := by
    have hi : Function.Injective pick := by
      intro p q he
      exact Subtype.ext ((hrep p).trans ((congrArg g he).trans (hrep q).symm))
    simpa only [Z, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe]
  have hmem {z : Index} (hz : z ∈ Z) : g z ∈ A := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
    rw [← hrep p]
    exact hXA p.property
  have hd (z w : Index) : dist (g z) (g w) = dist (point z) (point w) := f.dist_eq _ _
  have hw : ∀ x ∈ Z, ∀ y ∈ Z, dist (point x) (point y) ≤ diam (A : Set ℝ²) := by
    intro x hx y hy
    rw [← hd]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded (hmem hx) (hmem hy)
  have hf : ¬ ∃ a ∈ Z, ∃ b ∈ Z, ∃ c ∈ Z,
      dist (point a) (point b) = 1 ∧ dist (point a) (point c) = 1 ∧
        dist (point b) (point c) = 1 := by
    rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
    exact hfree ⟨g a,hmem ha,g b,hmem hb,g c,hmem hc,(hd a b).trans hab,
      (hd b c).trans hbc,(hd a c).trans hac⟩
  simpa only [hcard] using index_sites_bound diam_nonneg hw hf

/-- Finite cutoff for a triangle-free optimizer supported on a single
isometric copy of the triangular lattice. -/
theorem large_lattice_optimizer_has_triangle {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hn : 68 ≤ A.card) (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ A, ∃ z : Index, p = f (point z)) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r := by
  by_contra hfree
  let D := diam (A : Set ℝ²)
  have hD : 0 ≤ D := diam_nonneg
  have hκ : 0 ≤ κ := by unfold W57.LatticeThreshold.κ; positivity
  have hn' : (68 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hc : κ * D ^ 2 + 1 ≤ (A.card : ℝ) := W57.LatticeThreshold.minimum_count hA hmin
  have hb : 3 * (A.card : ℝ) ≤ 2 * κ * (D + 2) ^ 2 :=
    lattice_sites_bound (show A ⊆ A from fun _ h => h) f hX hfree
  by_cases hd : D ≤ 8.55
  · have hgap : 0 ≤ κ * ((8.55-D) * (D+12.55)) :=
      mul_nonneg hκ (mul_nonneg (sub_nonneg.mpr hd) (by linarith))
    nlinarith only [hn', hb, hgap, W57.LatticeThreshold.kappa_le]
  · have hgap : 0 ≤ κ * ((D-8.55) * (D+0.55)) :=
      mul_nonneg hκ (mul_nonneg (by linarith) (by linarith))
    nlinarith only [hc, hb, hgap, W57.LatticeThreshold.kappa_le]

#print axioms index_sites_bound
#print axioms lattice_sites_bound
#print axioms large_lattice_optimizer_has_triangle

end W57.SectorThreshold
