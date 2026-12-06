import Mathlib
set_option linter.unusedSectionVars false

/- Diagnostic replay. Fields of ReplayInputs below are explicit hypotheses. The original
optimizer proof bodies are retained. This file does not verify the imported hypotheses. -/
set_option linter.unusedSectionVars false
open Set Metric EuclideanGeometry
open scoped Classical Real BigOperators
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos99
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsSeparated (X : Finset Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)
def HasUnitTriangle (X : Finset Plane) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1
def diamPairs (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ dist p.1 p.2 = diam X)).image (fun p => s(p.1, p.2))
def contactGraph (X : Finset Plane) : SimpleGraph X where
  Adj x y := dist (x : Plane) y = 1
  symm := ⟨fun x y h => by simpa [dist_comm] using h⟩
  loopless := ⟨fun x h => by simp at h⟩
noncomputable def toC : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
end
end Erdos99
namespace E99.ContactMinimal
def TriangleFreeMinimizer (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
end E99.ContactMinimal
namespace E99.Skeleton
lemma sum_eq_two_mul_sum_sym2 {α : Type*} (E : Finset (α × α)) (T : Finset (Sym2 α))
    (hT : ∀ e : Sym2 α, e ∈ T ↔ ∃ z ∈ E, s(z.1, z.2) = e)
    (hswap : ∀ z ∈ E, z.swap ∈ E) (hne : ∀ z ∈ E, z.1 ≠ z.2) (f : Sym2 α → ℝ) :
    ∑ z ∈ E, f s(z.1, z.2) = 2 * ∑ e ∈ T, f e := by
  classical
  have hTE : T = E.image (fun z : α × α => s(z.1, z.2)) := by
    ext e
    rw [hT, Finset.mem_image]
  rw [hTE, Finset.mul_sum]
  symm
  refine Finset.sum_image' (fun z : α × α => f s(z.1, z.2)) fun z hz => ?_
  have hfilter : ∀ inst : DecidablePred fun j : α × α => s(j.1, j.2) = s(z.1, z.2),
      @Finset.filter _ (fun j : α × α => s(j.1, j.2) = s(z.1, z.2)) inst E = {z, z.swap} := by
    intro inst
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    · rintro (h | h)
      · rw [h]
        exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      · rw [h]
        exact ⟨hswap z hz, Or.inr ⟨rfl, rfl⟩⟩
  have hzs : z ≠ z.swap := fun h => hne z hz (congrArg Prod.fst h)
  have h2 : s(z.swap.1, z.swap.2) = s(z.1, z.2) := Sym2.eq_swap
  rw [hfilter, Finset.sum_pair hzs, h2]
  ring
lemma mem_diamPairs_iff {X : Finset ℝ²} {e : Sym2 ℝ²} :
    e ∈ Erdos99.diamPairs X ↔ ∃ z : ℝ² × ℝ²,
      ((z.1 ∈ X ∧ z.2 ∈ X) ∧ z.1 ≠ z.2 ∧ dist z.1 z.2 = diam (X : Set ℝ²)) ∧ s(z.1, z.2) = e := by
  have h : e ∈ Erdos99.diamPairs X ↔ ∃ z : ℝ² × ℝ²,
      ((z.1 ∈ X ∧ z.2 ∈ X) ∧ z.1 ≠ z.2 ∧ dist z.1 z.2 = Erdos99.diam X) ∧ s(z.1, z.2) = e := by
    simp only [Erdos99.diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact h
end E99.Skeleton
namespace W57.Circumcircle
noncomputable def det (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re
end W57.Circumcircle
open E99.ContactMinimal
namespace E99.DensityBound
class ReplayInputs : Prop where
  card_le_density_mul_sq (A : Finset ℝ²)
      (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
      (A.card : ℝ) ≤ π / (2 * √3) * (Metric.diam (A : Set ℝ²) + 2) ^ 2
export ReplayInputs (card_le_density_mul_sq)
end E99.DensityBound
namespace W57.ChordCount
class ReplayInputs : Prop where
  exists_connected_core_with_many_diameters {n : ℕ} {A : Finset ℝ²}
      (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
      ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
        (Erdos99.contactGraph C).Connected ∧
        diam (A : Set ℝ²) ≤ ((Erdos99.diamPairs C).card : ℝ)
export ReplayInputs (exists_connected_core_with_many_diameters)
end W57.ChordCount
namespace W57.ArcBuckets
class ReplayInputs : Prop where
  exists_close_triple (P : Finset ℂ) {D : ℝ} (hD : 2 ≤ D)
      (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D) :
      ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y < 13 ∧ dist x z < 13 ∧ dist y z < 13
export ReplayInputs (exists_close_triple)
end W57.ArcBuckets
namespace W57.Circumcircle
class ReplayInputs : Prop where
  chord_product {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖) :
      2 * ‖z‖ * |det (w - z) (v - z)| = dist z w * dist w v * dist v z
  abs_det_pos {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
      (hzw : z ≠ w) (hwv : w ≠ v) (hvz : v ≠ z) : 0 < |det (w - z) (v - z)|
export ReplayInputs (chord_product abs_det_pos)
end W57.Circumcircle
namespace W57.SharpBuckets
class ReplayInputs : Prop where
  lattice_radius_lt (P : Finset ℂ) {D : ℝ} {o s t : ℂ}
      (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D)
      (hcoset : ∀ p ∈ (P : Set ℂ), ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
      (hcov : Real.sqrt 3 / 2 ≤ |Circumcircle.det s t|) : D < 39.65
export ReplayInputs (lattice_radius_lt)
end W57.SharpBuckets
namespace W57.CyclicSpacing
class ReplayInputs : Prop where
  lattice_radius_le_35 (P : Finset ℂ) (k : ℕ) {D : ℝ} {o s t : ℂ}
      (hDk : D ≤ (k : ℝ)) (hcard : 2 * k ≤ P.card)
      (hnorm : ∀ z ∈ P, ‖z‖ = D)
      (hcoset : ∀ p ∈ (P : Set ℂ), ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
      (hcov : Real.sqrt 3 / 2 ≤ |Circumcircle.det s t|) : D ≤ 35
export ReplayInputs (lattice_radius_le_35)
end W57.CyclicSpacing
namespace W57.ColoredArcs
class ReplayInputs : Prop where
  radius_le_of_step_alphabet {m : ℕ} (hm : 0 < m) (P H : Finset ℂ) {D : ℝ}
      (hnorm : ∀ z ∈ P, ‖z‖ = D) (hc : 2 * D ≤ (P.card : ℝ))
      (color : ℂ → Fin m)
      (hsteps : ∀ x ∈ P, ∀ y ∈ P, color x = color y → dist x y < 13 * (m : ℝ) → y - x ∈ H) :
      D ≤ max (2 * (m : ℝ)) (2 * (H.card : ℝ))
  card_le_of_approx_alphabet {m : ℕ} (hm : 0 < m) (Q H : Finset ℂ) {D η : ℝ}
      (hD : 4*(13*(m : ℝ)+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
      (hn : ∀ x ∈ Q, ‖x‖ = D)
      (hs : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ dist x y) (color : ℂ → Fin m)
      (hsteps : ∀ x ∈ Q, ∀ y ∈ Q, color x = color y → dist x y < 13 * (m : ℝ) →
        ∃ t ∈ H, ‖(y-x)-t‖ ≤ η) :
      (Q.card : ℝ) ≤ D + (H.card : ℝ)*(12*D*η+2)
export ReplayInputs (radius_le_of_step_alphabet card_le_of_approx_alphabet)
end W57.ColoredArcs
section OptimizerReplay
variable [input0 : E99.DensityBound.ReplayInputs]
variable [input1 : W57.ChordCount.ReplayInputs]
variable [input2 : W57.ArcBuckets.ReplayInputs]
variable [input3 : W57.Circumcircle.ReplayInputs]
variable [input4 : W57.SharpBuckets.ReplayInputs]
variable [input5 : W57.CyclicSpacing.ReplayInputs]
variable [input6 : W57.ColoredArcs.ReplayInputs]
include input0 input1 input2 input3 input4 input5 input6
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
end W57.DiameterVectors
open Set Metric EuclideanGeometry
open scoped Classical InnerProductSpace
namespace W57.DiameterVectors
/-- Matching the starts (or the ends) of two oriented diameter chords is
a 1-Lipschitz map of their displacement vectors. -/
theorem endpoint_distances_le {p q r s : ℝ²}
    (hps : dist p s ≤ dist p q) (hrq : dist r q ≤ dist r s) :
    dist p r ≤ ‖(p - q) - (r - s)‖ ∧ dist q s ≤ ‖(p - q) - (r - s)‖ := by
  have h1 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hps
  have h2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hrq
  simp only [dist_eq_norm, norm_sub_sq_real] at h1 h2
  have hdot : ⟪p - r, q - s⟫_ℝ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [show (p - q) - (r - s) = (p - r) - (q - s) by abel]
  simp only [dist_eq_norm]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real (p-r) (q-s)]
    nlinarith only [hdot, sq_nonneg ‖q-s‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real (p-r) (q-s)]
    nlinarith only [hdot, sq_nonneg ‖p-r‖]
/-- The oriented diameter vectors are themselves a unit-separated set
whenever the original sites are unit-separated. -/
theorem unit_separated_displacements {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    {p q r s : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hs : s ∈ A)
    (hpq : dist p q = diam (A : Set ℝ²)) (hrs : dist r s = diam (A : Set ℝ²))
    (hdiff : p - q ≠ r - s) : 1 ≤ dist (p - q) (r - s) := by
  have hps : dist p s ≤ dist p q := by
    rw [hpq]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hs
  have hrq : dist r q ≤ dist r s := by
    rw [hrs]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hr hq
  obtain ⟨hstart,hend⟩ := endpoint_distances_le hps hrq
  rw [dist_eq_norm]
  by_cases he : p = r
  · have hqs : q ≠ s := by
      intro he'
      exact hdiff (congrArg₂ (· - ·) he he')
    exact (hA.1 q hq s hs hqs).trans hend
  · exact (hA.1 p hp r hr he).trans hstart
end W57.DiameterVectors
/-! A universal small nonzero triangle determinant among the oriented diameter
displacements of an original triangle-free minimizer, and a lattice coset obstruction. -/
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.DisplacementCluster
noncomputable def oriented (C : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (C ×ˢ C).filter (fun u => u.1 ≠ u.2 ∧ dist u.1 u.2 = diam (C : Set ℝ²))
noncomputable def vectors (C : Finset ℝ²) : Finset ℂ :=
  (oriented C).image (fun u => Erdos99.toC (u.1 - u.2))
/-- Orienting every unordered diametral pair produces two different vectors.
One vector determines both its endpoints by strict convexity. -/
theorem card_vectors (C : Finset ℝ²) :
    (vectors C).card = 2 * (Erdos99.diamPairs C).card := by
  classical
  have h := E99.Skeleton.sum_eq_two_mul_sum_sym2 (oriented C) (Erdos99.diamPairs C)
    (fun e => by
      rw [E99.Skeleton.mem_diamPairs_iff]
      simp only [oriented, Finset.mem_filter, Finset.mem_product])
    (fun z hz => by
      obtain ⟨hp, hne, hd⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩, Ne.symm hne,
        (dist_comm _ _).trans hd⟩)
    (fun z hz => (Finset.mem_filter.mp hz).2.1) (fun _ => (1 : ℝ))
  have hcard : (oriented C).card = 2 * (Erdos99.diamPairs C).card := by
    exact_mod_cast (by simpa using h : ((oriented C).card : ℝ) = 2 * ((Erdos99.diamPairs C).card : ℝ))
  rw [vectors, ← hcard]
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha'.1
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hb'.1
  obtain ⟨h₁,h₂⟩ := W57.DiameterVectors.endpoints_eq_of_displacement_eq
    hp hq hr hs ha'.2.2 (Erdos99.toC.injective he)
  exact Prod.ext h₁ h₂
theorem norm_vector {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    ‖z‖ = diam (C : Set ℝ²) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  rw [Erdos99.toC.norm_map, ← dist_eq_norm]
  exact (Finset.mem_filter.mp hu).2.2
/-- A triple of internal diameter vectors in an original triangle-free optimum
has positive determinant at most 2197/(2D). -/
theorem small_determinant {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hD : 2 ≤ diam (A : Set ℝ²)) :
    ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph C).Connected ∧
      ∃ x ∈ vectors C, ∃ y ∈ vectors C, ∃ z ∈ vectors C,
        0 < |W57.Circumcircle.det (y - x) (z - x)| ∧
        2 * diam (A : Set ℝ²) * |W57.Circumcircle.det (y - x) (z - x)| < 2197 := by
  obtain ⟨C,hCA,hdiam,hconn,hcount⟩ :=
    W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  have hc : 2 * diam (A : Set ℝ²) ≤ ((vectors C).card : ℝ) := by
    rw [card_vectors]
    push_cast
    linarith
  have hv : ∀ z ∈ vectors C, ‖z‖ = diam (A : Set ℝ²) :=
    fun z hz => (norm_vector hz).trans hdiam
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h₁,h₂,h₃⟩ :=
    W57.ArcBuckets.exists_close_triple (vectors C) hD hc hv
  have hyx := (hv y hy).trans (hv x hx).symm
  have hzx := (hv z hz).trans (hv x hx).symm
  refine ⟨C,hCA,hdiam,hconn,x,hx,y,hy,z,hz,
    W57.Circumcircle.abs_det_pos hyx hzx hxy hyz hxz.symm,?_⟩
  rw [← hv x hx, W57.Circumcircle.chord_product hyx hzx, dist_comm z x]
  have hxypos := dist_pos.mpr hxy
  have hyzpos := dist_pos.mpr hyz
  have hprod : dist x y * dist y z < 13 * (13 : ℝ) :=
    mul_lt_mul_of_pos_right h₁ hyzpos |>.trans (mul_lt_mul_of_pos_left h₃ (by norm_num))
  calc
    _ < (13 * (13 : ℝ)) * 13 := by
      exact (mul_lt_mul_of_pos_right hprod (dist_pos.mpr hxz)).trans
        (mul_lt_mul_of_pos_left h₂ (by norm_num))
    _ = _ := by norm_num
end W57.DisplacementCluster
/-! The number of short displacements actually used by a finite site set in
one translate of a separated additive subgroup. Each grain may have its own
subgroup and translate. Only finite sets of realized displacements are counted. -/
open Set Metric MeasureTheory EuclideanGeometry
open scoped BigOperators Classical
namespace W57.LocalDifferences
variable {E : Type*} [NormedAddCommGroup E]
/-- Distinct displacement vectors of length at most L between sites of X. -/
noncomputable def shortDifferences (X : Finset E) (L : ℝ) : Finset E := by
  classical
  exact ((X.product X).image (fun pq => pq.1 - pq.2)).filter (fun z => ‖z‖ ≤ L)
theorem mem_shortDifferences {X : Finset E} {L : ℝ} {z : E} :
    z ∈ shortDifferences X L ↔ (∃ p ∈ X, ∃ q ∈ X, p - q = z) ∧ ‖z‖ ≤ L := by
  classical
  constructor
  · intro hz
    obtain ⟨him,hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp him
    exact ⟨⟨p,(Finset.mem_product.mp hpq).1,q,(Finset.mem_product.mp hpq).2,he⟩,hn⟩
  · rintro ⟨⟨p,hp,q,hq,he⟩,hn⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,he⟩,hn⟩
/-- All realized differences of a coset belong to the subgroup. -/
theorem shortDifferences_mem_subgroup {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) {z : E} (hz : z ∈ shortDifferences X L) : z ∈ G := by
  obtain ⟨p,hp,q,hq,rfl⟩ := (mem_shortDifferences.mp hz).1
  simpa only [sub_sub_sub_cancel_right] using G.sub_mem (hX p hp) (hX q hq)
/-- Unit separation of the subgroup gives separation of the realized
increments, including increments that came from four different sites. -/
theorem separated_shortDifferences {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖)
    {v w : E} (hv : v ∈ shortDifferences X L) (hw : w ∈ shortDifferences X L) (hne : v ≠ w) :
    1 ≤ dist v w := by
  rw [dist_eq_norm]
  exact hG (v-w) (G.sub_mem (shortDifferences_mem_subgroup G o hX hv)
    (shortDifferences_mem_subgroup G o hX hw)) (sub_ne_zero.mpr hne)
/-- The verified FP19 finite density estimate applies to any finite
separated collection in a centered radius-L disk in the Euclidean plane. -/
theorem plane_card_le_density (S : Finset ℝ²) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) (hball : ∀ p ∈ S, ‖p‖ ≤ L) :
    (S.card : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) * (2 * L + 2)^2 := by
  have hd : diam (S : Set ℝ²) ≤ 2 * L := by
    apply diam_le_of_forall_dist_le (by linarith)
    intro x hx y hy
    rw [dist_eq_norm]
    linarith only [norm_sub_le x y,hball x hx,hball y hy]
  have hsq : (diam (S : Set ℝ²) + 2)^2 ≤ (2*L + 2)^2 :=
    (sq_le_sq₀ (by linarith only [show 0 ≤ diam (S : Set ℝ²) from diam_nonneg]) (by linarith)).mpr
      (by linarith only [hd])
  exact (E99.DensityBound.card_le_density_mul_sq S hsep).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))
private theorem disk_area (p : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) = ENNReal.ofReal (r^2 * Real.pi) := by
  rw [Complex.volume_ball,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
/-- The area of disjoint half-unit disks gives an explicit integer-scale
bound for complex increments, directly in the plane of diameter vectors. -/
theorem complex_card_le (S : Finset ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) (hball : ∀ p ∈ S, ‖p‖ ≤ L) :
    (S.card : ℝ) ≤ (2 * L + 1)^2 := by
  classical
  have hdis : (S : Set ℂ).PairwiseDisjoint (fun p => Metric.ball p (1/2)) := by
    intro p hp q hq hpq
    apply Metric.ball_disjoint_ball
    linarith only [hsep p hp q hq hpq]
  have hincl : (⋃ p ∈ S, Metric.ball p (1/2)) ⊆ Metric.ball (0 : ℂ) (L+1/2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p,hp,hxp⟩ := hx
    have ht := dist_triangle x p 0
    rw [dist_zero_right p] at ht
    exact Metric.mem_ball.mpr (by linarith only [ht,Metric.mem_ball.mp hxp,hball p hp])
  have hm := measure_mono (μ := volume) hincl
  rw [MeasureTheory.measure_biUnion_finset hdis (fun _ _ => measurableSet_ball),
    disk_area (0 : ℂ) (show 0 ≤ L+1/2 by linarith)] at hm
  simp only [disk_area _ (show (0 : ℝ) ≤ 1/2 by norm_num),Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  have hre := (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ (L+1/2)^2 * Real.pi by positivity)).mp hm
  have hscaled : (S.card : ℝ) * Real.pi ≤ (2*L+1)^2 * Real.pi := by
    nlinarith only [hre]
  exact (mul_le_mul_iff_of_pos_right Real.pi_pos).mp hscaled
/-- Explicit per-grain bound with a freely chosen subgroup and translate. -/
theorem shortDifferences_card {X : Finset ℂ} {L : ℝ} (hL : 0 ≤ L)
    (G : AddSubgroup ℂ) (o : ℂ) (hX : ∀ p ∈ X, p-o ∈ G)
    (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖) :
    ((shortDifferences X L).card : ℝ) ≤ (2*L+1)^2 :=
  complex_card_le _ hL (fun _ hp _ hq hne => separated_shortDifferences G o hX hG hp hq hne)
    (fun _ hp => (mem_shortDifferences.mp hp).2)
/-- Subgroups of different grains need no common lattice, basis, or
covolume. Increments that occur in multiple grains are counted just once. -/
theorem biUnion_shortDifferences_card {ι : Type*} (I : Finset ι)
    (X : ι → Finset ℂ) (G : ι → AddSubgroup ℂ) (o : ι → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hX : ∀ i ∈ I, ∀ p ∈ X i, p-o i ∈ G i)
    (hG : ∀ i ∈ I, ∀ z ∈ G i, z ≠ 0 → 1 ≤ ‖z‖) :
    ((I.biUnion (fun i => shortDifferences (X i) L)).card : ℝ) ≤ (I.card : ℝ) * (2*L+1)^2 := by
  classical
  have hc : (I.biUnion (fun i => shortDifferences (X i) L)).card ≤
      ∑ i ∈ I, (shortDifferences (X i) L).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ i ∈ I, ((shortDifferences (X i) L).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _i ∈ I, (2*L+1)^2 := Finset.sum_le_sum fun i hi =>
      shortDifferences_card hL (G i) (o i) (hX i hi) (hG i hi)
    _ = _ := by simp [nsmul_eq_mul]
end W57.LocalDifferences
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.EndpointColors
open W57.DisplacementCluster
private theorem represented {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    ∃ u ∈ oriented C, Erdos99.toC (u.1 - u.2) = z := Finset.mem_image.mp hz
/-- The oriented diameter endpoints for a vector in the image. -/
noncomputable def endpoints (C : Finset ℝ²) (z : ℂ) : ℝ² × ℝ² :=
  if h : z ∈ vectors C then Classical.choose (represented h) else (0, 0)
theorem endpoints_spec {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    endpoints C z ∈ oriented C ∧
      Erdos99.toC ((endpoints C z).1 - (endpoints C z).2) = z := by
  classical
  simpa only [endpoints, dif_pos hz] using Classical.choose_spec (represented hz)
/-- The color records the ordered pair of endpoint labels. The value away
from the diameter displacement set uses the label of the origin. -/
noncomputable def color {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (z : ℂ) : Fin (k*k) :=
  finProdFinEquiv (label (endpoints C z).1, label (endpoints C z).2)
/-- Complex increments between sites with the same label at distance at most R. -/
noncomputable def increments {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (R : ℝ) :
    Finset ℂ :=
  ((C ×ˢ C).filter (fun u => label u.1 = label u.2 ∧ ‖u.1-u.2‖ ≤ R)).image
    (fun u => Erdos99.toC (u.1-u.2))
theorem mem_increments_iff {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k} {R : ℝ} {u : ℂ} :
    u ∈ increments C label R ↔
      ∃ p ∈ C, ∃ q ∈ C, label p = label q ∧ ‖p-q‖ ≤ R ∧ Erdos99.toC (p-q) = u := by
  classical
  constructor
  · intro hu
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp hu
    obtain ⟨hmem,hl,hr⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hmem
    exact ⟨p,hp,q,hq,hl,hr,he⟩
  · rintro ⟨p,hp,q,hq,hl,hr,he⟩
    exact Finset.mem_image.mpr ⟨(p,q),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hl,hr⟩,he⟩
/-- Differences of two short within-label increments. -/
noncomputable def alphabet {k : ℕ} (C : Finset ℝ²) (label : ℝ² → Fin k) (R : ℝ) : Finset ℂ :=
  ((increments C label R) ×ˢ (increments C label R)).image (fun u => u.1-u.2)
theorem close_increment_data {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} {R : ℝ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ R) :
    let p := endpoints C z
    let q := endpoints C w
    label q.1 = label p.1 ∧ label q.2 = label p.2 ∧
      ‖q.1-p.1‖ ≤ R ∧ ‖q.2-p.2‖ ≤ R ∧
      Erdos99.toC (q.1-p.1) - Erdos99.toC (q.2-p.2) = w-z := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨hp,hpz⟩ := endpoints_spec hz
  obtain ⟨hq,hqw⟩ := endpoints_spec hw
  change p ∈ oriented C at hp
  change q ∈ oriented C at hq
  change Erdos99.toC (p.1-p.2) = z at hpz
  change Erdos99.toC (q.1-q.2) = w at hqw
  obtain ⟨hpC,_,hpdiam⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqC,_,hqdiam⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hpC
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hqC
  have hlabels : (label p.1, label p.2) = (label q.1, label q.2) :=
    finProdFinEquiv.injective he
  have h₁ : dist q.1 p.2 ≤ dist q.1 q.2 := by
    rw [hqdiam]
    exact dist_le_diam_of_mem C.finite_toSet.isBounded hq₁ hp₂
  have h₂ : dist p.1 q.2 ≤ dist p.1 p.2 := by
    rw [hpdiam]
    exact dist_le_diam_of_mem C.finite_toSet.isBounded hp₁ hq₂
  obtain ⟨hstart,hend⟩ := W57.DiameterVectors.endpoint_distances_le h₁ h₂
  have hlen : ‖(q.1-q.2)-(p.1-p.2)‖ = dist z w := by
    calc
      _ = ‖Erdos99.toC ((q.1-q.2)-(p.1-p.2))‖ := (Erdos99.toC.norm_map _).symm
      _ = ‖w-z‖ := by rw [map_sub, hqw, hpz]
      _ = dist z w := by rw [dist_comm z w, dist_eq_norm]
  refine ⟨congrArg Prod.fst hlabels.symm, congrArg Prod.snd hlabels.symm, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact hstart.trans (hlen.le.trans hclose)
  · rw [← dist_eq_norm]
    exact hend.trans (hlen.le.trans hclose)
  · calc
      _ = Erdos99.toC ((q.1-p.1)-(q.2-p.2)) := (map_sub _ _ _).symm
      _ = Erdos99.toC ((q.1-q.2)-(p.1-p.2)) := by congr 1 <;> abel
      _ = _ := by rw [map_sub, hqw, hpz]
/-- The difference of equally colored nearby diameter vectors lies in the
finite alphabet. The estimate holds at any prescribed cutoff. -/
theorem mem_alphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} {R : ℝ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ R) :
    w-z ∈ alphabet C label R := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (endpoints_spec hz).1).1
  obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (endpoints_spec hw).1).1
  have hstart : Erdos99.toC (q.1-p.1) ∈ increments C label R :=
    mem_increments_iff.mpr ⟨q.1,hq₁,p.1,hp₁,h₁,hs,rfl⟩
  have hend : Erdos99.toC (q.2-p.2) ∈ increments C label R :=
    mem_increments_iff.mpr ⟨q.2,hq₂,p.2,hp₂,h₂,ht,rfl⟩
  exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hstart, hend⟩, hstep⟩
theorem mem_alphabet_of_short {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {z w : ℂ} (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w)
    (hclose : dist z w < 13 * ((k*k : ℕ) : ℝ)) :
    w-z ∈ alphabet C label (13 * ((k*k : ℕ) : ℝ)) :=
  mem_alphabet_of_color_eq hz hw he hclose.le
/-- The union only ranges over the short increments realized in the supplied patches. -/
noncomputable def patchIncrements {k : ℕ} (X : Fin k → Finset ℂ) (L : ℝ) : Finset ℂ :=
  Finset.univ.biUnion (fun i => W57.LocalDifferences.shortDifferences (X i) L)
noncomputable def patchAlphabet {k : ℕ} (X : Fin k → Finset ℂ) (L : ℝ) : Finset ℂ :=
  (patchIncrements X L ×ˢ patchIncrements X L).image (fun u => u.1-u.2)
/-- Only the endpoints of the original diameter chords must belong to their
labeled patches. All other sites of C are unrestricted. -/
theorem mem_patchAlphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {X : Fin k → Finset ℂ} {z w : ℂ} {L : ℝ}
    (hcover : ∀ u ∈ oriented C, Erdos99.toC u.1 ∈ X (label u.1) ∧
      Erdos99.toC u.2 ∈ X (label u.2))
    (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ L) :
    w-z ∈ patchAlphabet X L := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := hcover p (endpoints_spec hz).1
  obtain ⟨hq₁,hq₂⟩ := hcover q (endpoints_spec hw).1
  have hmem {a b : ℝ²} (ha : Erdos99.toC a ∈ X (label a))
      (hb : Erdos99.toC b ∈ X (label b)) (hl : label a = label b) (hd : ‖a-b‖ ≤ L) :
      Erdos99.toC (a-b) ∈ patchIncrements X L := by
    apply Finset.mem_biUnion.mpr
    refine ⟨label a, Finset.mem_univ _, W57.LocalDifferences.mem_shortDifferences.mpr ?_⟩
    refine ⟨⟨Erdos99.toC a, ha, Erdos99.toC b, ?_, (map_sub _ _ _).symm⟩, ?_⟩
    · rw [hl]
      exact hb
    · rw [Erdos99.toC.norm_map]
      exact hd
  have hstart := hmem hq₁ hp₁ h₁ hs
  have hend := hmem hq₂ hp₂ h₂ ht
  exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hstart, hend⟩, hstep⟩
end W57.EndpointColors
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.DisplacementCluster
/-- Original diameter vectors from a full-diameter subset are also original
diameter vectors of the ambient configuration. -/
theorem vectors_subset {A C : Finset ℝ²} (hC : C ⊆ A)
    (hD : diam (C : Set ℝ²) = diam (A : Set ℝ²)) : vectors C ⊆ vectors A := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hm,hne,hd⟩ := Finset.mem_filter.mp hu
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
  exact Finset.mem_image.mpr ⟨u,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC hp,hC hq⟩,hne,hd.trans hD⟩,rfl⟩
/-- An optimizer whose diameter vectors lie on a lattice coset of covolume
at least √3/2 cannot be triangle-free once its diameter reaches 39.65.
The sites themselves need not lie on a lattice. -/
theorem diameter_lt_of_lattice_vectors {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) : diam (A : Set ℝ²) < 39.65 := by
  obtain ⟨C,hC,hD,_,hcount⟩ := W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  apply W57.SharpBuckets.lattice_radius_lt (vectors C) (o := o) (s := s) (t := t)
  · rw [card_vectors]
    push_cast
    linarith
  · exact fun z hz => (norm_vector hz).trans hD
  · exact fun z hz => hcoset z (vectors_subset hC hD hz)
  · exact hcov
/-- A cardinality-only cutoff for the same class of original optimizers. -/
theorem lattice_vectors_force_triangle {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hn : 1574 ≤ n) (hcard : A.card = n) (hsep : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  by_contra hnot
  have hD := diameter_lt_of_lattice_vectors
    (show E99.ContactMinimal.TriangleFreeMinimizer n A from ⟨hcard,hsep,hmin,hnot⟩)
    (by omega) hcoset hcov
  have hc := E99.DensityBound.card_le_density_mul_sq A hsep.1
  rw [hcard] at hc
  have hden : Real.pi / (2 * Real.sqrt 3) ≤ 0.907 := by
    have hs : (1.732 : ℝ) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mpr
    linarith [Real.pi_lt_d4]
  have hs : (diam (A : Set ℝ²) + 2)^2 < (41.65 : ℝ)^2 := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_right hden (sq_nonneg (diam (A : Set ℝ²) + 2))
  have hn' : (1574 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
end W57.DisplacementCluster
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.DisplacementCluster
/-- Counting unoriented diameter chords as an integer gives the sharp
cyclic-spacing cutoff for the original diameter-vector lattice hypothesis. -/
theorem diameter_le_35_of_lattice_vectors {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) : diam (A : Set ℝ²) ≤ 35 := by
  obtain ⟨C,hC,hD,_,hcount⟩ := W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  apply W57.CyclicSpacing.lattice_radius_le_35 (vectors C) (Erdos99.diamPairs C).card
    (o := o) (s := s) (t := t)
  · linarith
  · exact (card_vectors C).symm.le
  · exact fun z hz => (norm_vector hz).trans hD
  · exact fun z hz => hcoset z (vectors_subset hC hD hz)
  · exact hcov
/-- A cardinality-only cutoff for the same class of original optimizers. -/
theorem lattice_vectors_force_triangle_1242 {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hn : 1242 ≤ n) (hcard : A.card = n) (hsep : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  by_contra hnot
  have hD := diameter_le_35_of_lattice_vectors
    (show E99.ContactMinimal.TriangleFreeMinimizer n A from ⟨hcard,hsep,hmin,hnot⟩)
    (by omega) hcoset hcov
  have hc := E99.DensityBound.card_le_density_mul_sq A hsep.1
  rw [hcard] at hc
  have hden : Real.pi / (2 * Real.sqrt 3) ≤ 0.907 := by
    have hs : (1.732 : ℝ) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mpr
    linarith [Real.pi_lt_d4]
  have hs : (diam (A : Set ℝ²) + 2)^2 ≤ (37 : ℝ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_right hden (sq_nonneg (diam (A : Set ℝ²) + 2))
  have hn' : (1242 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
end W57.DisplacementCluster
/-! Replace each original diameter endpoint by a site in its assigned
finite patch. Error in each endpoint increment is at most twice the
endpoint error, and error in the difference of the two increments is at
most four times the endpoint error. -/
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.EndpointColors
open W57.DisplacementCluster
/-- Subtraction is Lipschitz in each of its two entries. -/
private theorem sub_error {a b u v : ℂ} {δ : ℝ}
    (ha : ‖a-u‖ ≤ δ) (hb : ‖b-v‖ ≤ δ) :
    ‖(a-b)-(u-v)‖ ≤ 2*δ := by
  rw [show (a-b)-(u-v) = (a-u)-(b-v) by abel]
  linarith only [norm_sub_le (a-u) (b-v),ha,hb]
/-- A short same-label physical increment has a nearby short increment
in the finite patch. The label's patch is independent of other patches. -/
private theorem approximate_increment {k : ℕ} {X : Fin k → Finset ℂ}
    {label : ℝ² → Fin k} {site : ℝ² → ℂ} {L ε : ℝ} {a b : ℝ²}
    (ha : site a ∈ X (label a)) (hna : ‖Erdos99.toC a-site a‖ ≤ ε)
    (hb : site b ∈ X (label b)) (hnb : ‖Erdos99.toC b-site b‖ ≤ ε)
    (hl : label a = label b) (hd : ‖a-b‖ ≤ L) :
    site a-site b ∈ patchIncrements X (L+2*ε) ∧
      ‖Erdos99.toC (a-b)-(site a-site b)‖ ≤ 2*ε := by
  have herr := sub_error hna hnb
  rw [← map_sub Erdos99.toC a b] at herr
  have hbase : ‖Erdos99.toC (a-b)‖ ≤ L := by rwa [Erdos99.toC.norm_map]
  have hbound : ‖site a-site b‖ ≤ L+2*ε := by
    calc
      _ = ‖Erdos99.toC (a-b) - (Erdos99.toC (a-b) - (site a-site b))‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hbase herr)
  refine ⟨Finset.mem_biUnion.mpr ⟨label a,Finset.mem_univ _,?_⟩,herr⟩
  apply W57.LocalDifferences.mem_shortDifferences.mpr
  refine ⟨⟨site a,ha,site b,?_,rfl⟩,hbound⟩
  rw [hl]
  exact hb
/-- Only actual diameter endpoints have to be close to their selected patch
sites. Equally colored diameter displacements at distance at most L are
within 4ε of an alphabet difference measured with cutoff L+2ε. -/
theorem exists_near_patchAlphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {site : ℝ² → ℂ} {X : Fin k → Finset ℂ} {z w : ℂ} {L ε : ℝ}
    (hcover : ∀ u ∈ oriented C,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε))
    (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ L) :
    ∃ t ∈ patchAlphabet X (L+2*ε), ‖(w-z)-t‖ ≤ 4*ε := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := hcover p (endpoints_spec hz).1
  obtain ⟨hq₁,hq₂⟩ := hcover q (endpoints_spec hw).1
  obtain ⟨ht₁,he₁⟩ := approximate_increment (X := X) (label := label) (site := site)
    (a := q.1) (b := p.1) hq₁.1 hq₁.2 hp₁.1 hp₁.2 h₁ hs
  obtain ⟨ht₂,he₂⟩ := approximate_increment (X := X) (label := label) (site := site)
    (a := q.2) (b := p.2) hq₂.1 hq₂.2 hp₂.1 hp₂.2 h₂ ht
  have he₄ := sub_error he₁ he₂
  rw [hstep] at he₄
  refine ⟨(site q.1-site p.1)-(site q.2-site p.2),?_,?_⟩
  · exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨ht₁,ht₂⟩,rfl⟩
  · calc
      _ ≤ 2*(2*ε) := he₄
      _ = 4*ε := by ring
end W57.EndpointColors
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.Multigrain
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences
/-- Every sufficiently populated triangle-free optimizer has at least
twice its diameter in distinct oriented diameter vectors of its original sites. -/
theorem original_vectors_count {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    2 * diam (A : Set ℝ²) ≤ ((vectors A).card : ℝ) := by
  obtain ⟨C,hCA,hD,_,hcount⟩ := W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  have hcard := Finset.card_le_card (vectors_subset hCA hD)
  rw [card_vectors] at hcard
  have hreal : 2 * ((Erdos99.diamPairs C).card : ℝ) ≤ ((vectors A).card : ℝ) := by
    exact_mod_cast hcard
  linarith
/-- A finite alphabet of all within-label short differences is enough to
bound the diameter, even if different labels have incommensurate lattices. -/
theorem finite_increment_bound {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) :
    let m := k * k
    let H := alphabet A label (13 * (m : ℝ))
    diam (A : Set ℝ²) ≤ max (2 * (m : ℝ)) (2 * (H.card : ℝ)) := by
  exact W57.ColoredArcs.radius_le_of_step_alphabet (Nat.mul_pos hk hk) _ _
    (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
    (fun _ hx _ hy he hd => mem_alphabet_of_short hx hy he hd)
end W57.Multigrain
namespace W57.Multigrain
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences
/-- The endpoint cover allows k unrelated translates, each of a separate
one-separated additive subgroup. No site away from the diameter is restricted. -/
theorem bound_of_covered_endpoints {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hsep : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    (hcovers : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      ∃ i, Erdos99.toC p - o i ∈ G i) :
    let m := k*k
    diam (A : Set ℝ²) ≤ max (2 * (m : ℝ)) (2 * ((k : ℝ) * (26 * (m : ℝ) + 1)^2)^2) := by
  classical
  let m := k*k
  let L : ℝ := 13 * (m : ℝ)
  let label (p : ℝ²) : Fin k :=
    if h : ∃ i, Erdos99.toC p - o i ∈ G i then h.choose else ⟨0,hk⟩
  have hlab {p : ℝ²} (hp : ∃ i, Erdos99.toC p - o i ∈ G i) :
      Erdos99.toC p - o (label p) ∈ G (label p) := by
    simpa only [label,dif_pos hp] using hp.choose_spec
  let X (i : Fin k) := (A.image Erdos99.toC).filter (fun z => z-o i ∈ G i)
  have hX : ∀ u ∈ oriented A,
      Erdos99.toC u.1 ∈ X (label u.1) ∧ Erdos99.toC u.2 ∈ X (label u.2) := by
    intro u hu
    obtain ⟨huA,_,hd⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp huA
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hlab (hcovers _ hp _ hq hd)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq,hlab (hcovers _ hq _ hp ((dist_comm _ _).trans hd))⟩⟩
  let F := patchIncrements X L
  let H := patchAlphabet X L
  have hbound : diam (A : Set ℝ²) ≤ max (2*(m : ℝ)) (2*(H.card : ℝ)) :=
    W57.ColoredArcs.radius_le_of_step_alphabet (Nat.mul_pos hk hk) (vectors A) H
      (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
      (fun _ hx _ hy he hdist => mem_patchAlphabet_of_color_eq hX hx hy he hdist.le)
  have hf := biUnion_shortDifferences_card (Finset.univ : Finset (Fin k)) X G o
    (show 0 ≤ L by dsimp [L]; positivity)
    (fun i _ z hz => (Finset.mem_filter.mp hz).2) (fun i _ => hsep i)
  have hfr : (F.card : ℝ) ≤ (k : ℝ) * (26*(m : ℝ)+1)^2 := by
    simpa only [F,patchIncrements,Finset.card_univ,Fintype.card_fin,L,
      show (2:ℝ)* (13 * (m : ℝ)) = 26 * (m : ℝ) by ring] using hf
  have hnat : H.card ≤ (F ×ˢ F).card := Finset.card_image_le
  rw [Finset.card_product] at hnat
  have hreal : (H.card : ℝ) ≤ (F.card : ℝ) * (F.card : ℝ) := by exact_mod_cast hnat
  have hs : (F.card : ℝ) * (F.card : ℝ) ≤ ((k : ℝ) * (26*(m : ℝ)+1)^2)^2 := by
    rw [pow_two ((k : ℝ) * _)]
    exact mul_le_mul hfr hfr (Nat.cast_nonneg _) (by positivity)
  exact hbound.trans (max_le_max_left _ (mul_le_mul_of_nonneg_left (hreal.trans hs) (by norm_num)))
end W57.Multigrain
namespace W57.Multigrain
/-- For every fixed number of lattice patches there is one cardinality cutoff
that works for all choices of orientations, translations and separated subgroups.
Only diameter endpoints must be covered. -/
theorem eventually_triangle_of_covered_endpoints (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
      ∀ (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ),
      (∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
        ∃ i, Erdos99.toC p - o i ∈ G i) →
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  let m := k*k
  let B : ℝ := max (2*(m : ℝ)) (2*((k : ℝ)*(26*(m : ℝ)+1)^2)^2)
  let c := Real.pi / (2 * Real.sqrt 3)
  obtain ⟨t, ht⟩ := exists_nat_gt (c*(B+2)^2)
  refine ⟨max t 3,?_⟩
  intro n hn A hcard hmin hopt G o hG hcover
  by_contra hno
  have htf : E99.ContactMinimal.TriangleFreeMinimizer n A := ⟨hcard,hmin,hopt,hno⟩
  have hd : diam (A : Set ℝ²) ≤ B := bound_of_covered_endpoints htf
    ((le_max_right t 3).trans hn) hk G o hG hcover
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hs : (diam (A : Set ℝ²) + 2)^2 ≤ (B+2)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hs (show 0 ≤ c by dsimp [c]; positivity)
  have hpack := E99.DensityBound.card_le_density_mul_sq A hmin.1
  change (A.card : ℝ) ≤ c*(diam (A : Set ℝ²)+2)^2 at hpack
  rw [hcard] at hpack
  have hnt : t ≤ n := (le_max_left t 3).trans hn
  have hnt' : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
  linarith only [ht,hbound,hpack,hnt']
end W57.Multigrain
namespace W57.Multigrain
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences
/-- The actual critical sites in complex coordinates, taking both ends of all
original diameters. -/
noncomputable def diameterSites (A : Finset ℝ²) : Finset ℂ :=
  (oriented A).image (fun u => Erdos99.toC u.1) ∪
  (oriented A).image (fun u => Erdos99.toC u.2)
/-- Unrestricted local complexity of every sufficiently large triangle-free
optimizer. Even among its diameter endpoints, the distinct realized vector
differences of norm at most 13 number at least sqrt(D/2). -/
theorem many_short_endpoint_steps {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hD : 2 < diam (A : Set ℝ²)) :
    diam (A : Set ℝ²) ≤ 2 * (((shortDifferences (diameterSites A) 13).card : ℝ)^2) := by
  classical
  let X : Fin 1 → Finset ℂ := fun _ => diameterSites A
  let label : ℝ² → Fin 1 := fun _ => 0
  have hcover : ∀ u ∈ oriented A,
      Erdos99.toC u.1 ∈ X (label u.1) ∧ Erdos99.toC u.2 ∈ X (label u.2) := by
    intro u hu
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  let F := shortDifferences (diameterSites A) 13
  let H := patchAlphabet X 13
  have hfact : patchIncrements X 13 = F := by
    ext z
    simp [patchIncrements,X,F]
  have hcount : H.card ≤ (F ×ˢ F).card := by
    change ((patchIncrements X 13 ×ˢ patchIncrements X 13).image _).card ≤ _
    rw [hfact]
    exact Finset.card_image_le
  have hnat : H.card ≤ F.card * F.card := by simpa using hcount
  have hr : (H.card : ℝ) ≤ (F.card : ℝ) * (F.card : ℝ) := by exact_mod_cast hnat
  have hd : diam (A : Set ℝ²) ≤ max 2 (2*(H.card : ℝ)) := by
    have hb := W57.ColoredArcs.radius_le_of_step_alphabet (m := 1*1) (by decide) (vectors A) H
      (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
      (fun _ hx _ hy he hclose => mem_patchAlphabet_of_color_eq (L := 13) hcover hx hy he
        (by norm_num at hclose; exact hclose.le))
    simpa using hb
  rcases le_max_iff.mp hd with h | h
  · exact False.elim ((not_le_of_gt hD) h)
  · change diam (A : Set ℝ²) ≤ 2 * (F.card : ℝ)^2
    nlinarith only [hr,h]
end W57.Multigrain
open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.Multigrain
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences
theorem vector_separation {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    {z w : ℂ} (hz : z ∈ vectors A) (hw : w ∈ vectors A) (hne : z ≠ w) : 1 ≤ dist z w := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hpA,_,hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqA,_,hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpA
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hqA
  rw [Erdos99.toC.dist_map]
  exact W57.DiameterVectors.unit_separated_displacements hA ha hb hc hd hpd hqd
    (fun e => hne (congrArg Erdos99.toC e))
/-- A uniform bound on a dense circle's short-step alphabet when all
diameter endpoints have approximants from the indicated finite patches. -/
theorem approximate_endpoint_bound {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) (site : ℝ² → ℂ) (X : Fin k → Finset ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/16)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hcover : ∀ u ∈ oriented A,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε)) :
    let D := diam (A : Set ℝ²)
    let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
    D ≤ (H.card : ℝ)*(48*D*ε+2) := by
  let D := diam (A : Set ℝ²)
  let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
  have h := W57.ColoredArcs.card_le_of_approx_alphabet (Nat.mul_pos hk hk) (vectors A) H hD
    (show 0 ≤ 4*ε by linarith) (show 4*ε ≤ 1/4 by linarith)
    (fun _ hz => norm_vector hz)
    (fun _ hz _ hw hne => vector_separation hA.2.1 hz hw hne) (color A label)
    (fun _ hx _ hy he hnear => exists_near_patchAlphabet_of_color_eq hcover hx hy he hnear.le)
  have hc := original_vectors_count hA hn
  change 2*D ≤ ((vectors A).card : ℝ) at hc
  change ((vectors A).card : ℝ) ≤ D + (H.card : ℝ)*(12*D*(4*ε)+2) at h
  change D ≤ (H.card : ℝ)*(48*D*ε+2)
  nlinarith only [hc,h]
/-- Once the error and the alphabet size have product at most 1/96, the
diameter of a triangle-free optimizer cannot exceed four times that size.
Together with the uniform per-patch packing bound this tolerates a positive
perturbation independent of the cardinality of the configuration. -/
theorem diameter_le_four_alphabet {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) (site : ℝ² → ℂ) (X : Fin k → Finset ℂ) {ε K : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/16)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hcover : ∀ u ∈ oriented A,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε))
    (hK : ((patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)).card : ℝ) ≤ K)
    (hηK : 96 * K * ε ≤ 1) : diam (A : Set ℝ²) ≤ 4*K := by
  have hd := approximate_endpoint_bound hA hn hk label site X hε hsmall hD hcover
  dsimp only at hd
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have h₁ := mul_le_mul_of_nonneg_right hK (show 0 ≤ 48*diam (A : Set ℝ²)*ε+2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hηK hpos
  nlinarith only [hd,h₁,h₂]
end W57.Multigrain
/-! At fixed k, the diameter endpoints of a sufficiently large triangle-free
optimizer cannot all lie in a fixed positive tolerance of k arbitrary
translated, one-separated additive subgroups. The subgroups, translations,
and endpoint assignments may all vary with the optimizer. -/
open Set Metric EuclideanGeometry
open scoped Classical
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences
namespace W57.Multigrain
/-- Uniform upper bound on the finite difference alphabet. -/
def tubeAlphabetBudget (k : ℕ) : ℝ :=
  ((k : ℝ) * (26 * ((k*k : ℕ) : ℝ) + 2)^2)^2
/-- A positive endpoint tolerance depending only on the number of patches. -/
noncomputable def endpointTolerance (k : ℕ) : ℝ := min (1/16) (1 / (96 * (tubeAlphabetBudget k + 1)))
theorem endpointTolerance_pos (k : ℕ) : 0 < endpointTolerance k := by
  have hK : 0 ≤ tubeAlphabetBudget k := sq_nonneg _
  exact lt_min (by norm_num) (div_pos one_pos (by positivity))
private theorem small_error_times_budget (k : ℕ) :
    96 * tubeAlphabetBudget k * endpointTolerance k ≤ 1 := by
  have hK : 0 ≤ tubeAlphabetBudget k := sq_nonneg _
  have hd : 0 < 96 * (tubeAlphabetBudget k + 1) := by positivity
  have hmin : endpointTolerance k ≤ 1 / (96 * (tubeAlphabetBudget k + 1)) := min_le_right _ _
  have hmult := (le_div_iff₀ hd).mp hmin
  nlinarith only [hmult,(endpointTolerance_pos k).le]
private theorem patch_budget {k : ℕ} (X : Fin k → Finset ℂ) (G : Fin k → AddSubgroup ℂ)
    (o : Fin k → ℂ) (hX : ∀ i, ∀ z ∈ X i, z-o i ∈ G i)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/16) :
    ((patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)).card : ℝ)
      ≤ tubeAlphabetBudget k := by
  classical
  let L : ℝ := 13 * ((k*k : ℕ) : ℝ)
  let F := patchIncrements X (L+2*ε)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hf := biUnion_shortDifferences_card (Finset.univ : Finset (Fin k)) X G o
    (show 0 ≤ L+2*ε by positivity) (fun i _ => hX i) (fun i _ => hG i)
  have hfc : (F.card : ℝ) ≤ (k : ℝ) * (2*(L+2*ε)+1)^2 := by
    simpa only [F,patchIncrements,Finset.card_univ,Fintype.card_fin] using hf
  have hw : 2*(L+2*ε)+1 ≤ 26*((k*k : ℕ) : ℝ)+2 := by
    dsimp only [L]
    linarith only [he]
  have hs : (2*(L+2*ε)+1)^2 ≤ (26*((k*k : ℕ) : ℝ)+2)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hw
  have hfr := hfc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k))
  have hnat : (patchAlphabet X (L+2*ε)).card ≤ (F ×ˢ F).card := Finset.card_image_le
  rw [Finset.card_product] at hnat
  have hr : ((patchAlphabet X (L+2*ε)).card : ℝ) ≤ (F.card : ℝ)*(F.card : ℝ) := by
    exact_mod_cast hnat
  have hfrsq : (F.card : ℝ)^2 ≤ ((k : ℝ)*(26*((k*k : ℕ) : ℝ)+2)^2)^2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hfr
  exact hr.trans (by simpa only [tubeAlphabetBudget,pow_two] using hfrsq)
/-- A diameter bound uniform over all subgroup choices and even all
assignments of diameter endpoints to those subgroups. -/
theorem bound_of_endpoint_tubes {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    (hc : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ endpointTolerance k) :
    diam (A : Set ℝ²) ≤
      max (4*(13*((k*k : ℕ) : ℝ)+1)) (4*tubeAlphabetBudget k) := by
  classical
  by_cases hd : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²)
  · let P (p : ℝ²) (j : Fin k × ℂ) : Prop :=
      j.2-o j.1 ∈ G j.1 ∧ ‖Erdos99.toC p-j.2‖ ≤ endpointTolerance k
    let pick (p : ℝ²) : Fin k × ℂ :=
      if h : ∃ j, P p j then h.choose else (⟨0,hk⟩,0)
    let label (p : ℝ²) : Fin k := (pick p).1
    let site (p : ℝ²) : ℂ := (pick p).2
    let X (i : Fin k) : Finset ℂ := (A.image site).filter (fun z => z-o i ∈ G i)
    have hpick {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
        (hdiam : dist p q = diam (A : Set ℝ²)) :
        site p - o (label p) ∈ G (label p) ∧
        ‖Erdos99.toC p-site p‖ ≤ endpointTolerance k := by
      obtain ⟨i,z,hzi,hnear⟩ := hc p hp q hq hdiam
      have hex : ∃ j, P p j := ⟨(i,z),hzi,hnear⟩
      change P p (pick p)
      simpa only [pick,dif_pos hex] using hex.choose_spec
    have hcover : ∀ u ∈ oriented A,
        (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ endpointTolerance k) ∧
        (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ endpointTolerance k) := by
      intro u hu
      obtain ⟨hum,_,huD⟩ := Finset.mem_filter.mp hu
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hum
      have hs := hpick hp hq huD
      have ht := hpick hq hp ((dist_comm _ _).trans huD)
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem site hp,hs.1⟩,hs.2⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem site hq,ht.1⟩,ht.2⟩⟩
    have hbudget := patch_budget X G o (fun _ _ hz => (Finset.mem_filter.mp hz).2) hG
      (endpointTolerance_pos k).le (min_le_left _ _)
    have hb := diameter_le_four_alphabet hA hn hk label site X (endpointTolerance_pos k).le
      (show endpointTolerance k ≤ 1/16 from min_le_left _ _) hd hcover hbudget
      (small_error_times_budget k)
    exact hb.trans (le_max_right _ _)
  · exact (lt_of_not_ge hd).le.trans (le_max_left _ _)
/-- For every fixed positive k, one strictly positive tolerance and one
cardinality threshold work for all choices of k translates of
one-separated additive subgroups. Only diameter endpoints are tested. -/
theorem eventually_triangle_of_endpoint_tubes (k : ℕ) (hk : 0 < k) :
    0 < endpointTolerance k ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², A.card = n → Erdos99.HasMinDist1 A →
        IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
          {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
        ∀ (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ),
          (∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) →
          (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
            ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ endpointTolerance k) →
          ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  let B : ℝ := max (4*(13*((k*k : ℕ) : ℝ)+1)) (4*tubeAlphabetBudget k)
  let c := Real.pi / (2*Real.sqrt 3)
  obtain ⟨t,ht⟩ := exists_nat_gt (c*(B+2)^2)
  refine ⟨endpointTolerance_pos k,max t 3,?_⟩
  intro n hn A hcard hmin hopt G o hG hc
  by_contra hno
  have htf : E99.ContactMinimal.TriangleFreeMinimizer n A := ⟨hcard,hmin,hopt,hno⟩
  have hd : diam (A : Set ℝ²) ≤ B :=
    bound_of_endpoint_tubes htf ((le_max_right t 3).trans hn) hk G o hG hc
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hs : (diam (A : Set ℝ²)+2)^2 ≤ (B+2)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hs (show 0 ≤ c by dsimp [c]; positivity)
  have hpack := E99.DensityBound.card_le_density_mul_sq A hmin.1
  change (A.card : ℝ) ≤ c*(diam (A : Set ℝ²)+2)^2 at hpack
  rw [hcard] at hpack
  have hnt : t ≤ n := (le_max_left t 3).trans hn
  have hnt' : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
  linarith only [ht,hbound,hpack,hnt']
end W57.Multigrain
namespace W57.Multigrain
/-- Unordered original diameter chords for which both original endpoints
belong to S. Reversing the orientation leaves the element of Sym2 unchanged. -/
noncomputable def coveredDiameterPairs (A S : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  ((oriented A).filter (fun u => u.1 ∈ S ∧ u.2 ∈ S)).image (fun u => s(u.1,u.2))
private theorem covered_subset (A S : Finset ℝ²) : coveredDiameterPairs A S ⊆ Erdos99.diamPairs A := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨huA,_⟩ := Finset.mem_filter.mp hu
  obtain ⟨hpq,hne,hd⟩ := Finset.mem_filter.mp huA
  exact E99.Skeleton.mem_diamPairs_iff.mpr ⟨u,⟨Finset.mem_product.mp hpq,hne,hd⟩,rfl⟩
private theorem covered_card_le {n k : ℕ} {A S : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hk : 0 < k) (hSA : S ⊆ A)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/16) (hprod : 192*tubeAlphabetBudget k*ε ≤ 1)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hDK : 8*tubeAlphabetBudget k ≤ diam (A : Set ℝ²))
    (hc : ∀ p ∈ S, ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε) :
    ((coveredDiameterPairs A S).card : ℝ) ≤ 3*diam (A : Set ℝ²)/4 := by
  classical
  by_cases hnon : (coveredDiameterPairs A S).Nonempty
  · obtain ⟨e,helem⟩ := hnon
    obtain ⟨a,ha,_⟩ := Finset.mem_image.mp helem
    obtain ⟨haA,hap,haq⟩ := Finset.mem_filter.mp ha
    have had := (Finset.mem_filter.mp haA).2.2
    have hDS : diam (S : Set ℝ²) = diam (A : Set ℝ²) := by
      apply le_antisymm (diam_mono (Finset.coe_subset.mpr hSA) A.finite_toSet.isBounded)
      rw [← had]
      exact dist_le_diam_of_mem S.finite_toSet.isBounded hap haq
    have hsub : coveredDiameterPairs A S ⊆ Erdos99.diamPairs S := by
      intro e helem
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp helem
      obtain ⟨huA,hp,hq⟩ := Finset.mem_filter.mp hu
      obtain ⟨_,hne,hd⟩ := Finset.mem_filter.mp huA
      exact E99.Skeleton.mem_diamPairs_iff.mpr ⟨u,⟨⟨hp,hq⟩,hne,hd.trans hDS.symm⟩,rfl⟩
    let P (p : ℝ²) (j : Fin k × ℂ) : Prop :=
      j.2-o j.1 ∈ G j.1 ∧ ‖Erdos99.toC p-j.2‖ ≤ ε
    let pick (p : ℝ²) : Fin k × ℂ :=
      if h : ∃ j, P p j then h.choose else (⟨0,hk⟩,0)
    let label (p : ℝ²) : Fin k := (pick p).1
    let site (p : ℝ²) : ℂ := (pick p).2
    let X (i : Fin k) := (S.image site).filter (fun z => z-o i ∈ G i)
    have hpick (p : ℝ²) (hp : p ∈ S) :
        site p ∈ X (label p) ∧ ‖Erdos99.toC p-site p‖ ≤ ε := by
      obtain ⟨i,z,hzi,hnear⟩ := hc p hp
      have hex : ∃ j, P p j := ⟨(i,z),hzi,hnear⟩
      have hw : P p (pick p) := by simpa only [pick,dif_pos hex] using hex.choose_spec
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hw.1⟩,hw.2⟩
    have hcover : ∀ u ∈ oriented S,
        (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
        (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε) := by
      intro u hu
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
      exact ⟨hpick _ hp,hpick _ hq⟩
    let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
    have hK : (H.card : ℝ) ≤ tubeAlphabetBudget k :=
      patch_budget X G o (fun _ _ hz => (Finset.mem_filter.mp hz).2) hG hε he
    have hVS := vectors_subset hSA hDS
    have hcount := W57.ColoredArcs.card_le_of_approx_alphabet (Nat.mul_pos hk hk)
      (vectors S) H hD (show 0 ≤ 4*ε by linarith) (show 4*ε ≤ 1/4 by linarith)
      (fun _ hz => (norm_vector hz).trans hDS)
      (fun _ hz _ hw hne => vector_separation hA.2.1 (hVS hz) (hVS hw) hne)
      (color S label) (fun _ hz _ hw hcol hd =>
        exists_near_patchAlphabet_of_color_eq hcover hz hw hcol hd.le)
    rw [card_vectors] at hcount
    push_cast at hcount
    have hd0 : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
    have hstep := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ 12*diam (A : Set ℝ²)*(4*ε)+2 by positivity)
    have hp := mul_le_mul_of_nonneg_right hprod hd0
    have hs : ((coveredDiameterPairs A S).card : ℝ) ≤ ((Erdos99.diamPairs S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    nlinarith only [hcount,hstep,hp,hDK,hs]
  · have hc : (coveredDiameterPairs A S).card = 0 := by
      have hzero : ¬ 0 < (coveredDiameterPairs A S).card := fun h => hnon (Finset.card_pos.mp h)
      omega
    rw [hc,Nat.cast_zero]
    have hd0 : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
    positivity
/-- For each prescribed family of k tubes, at least D/4 unordered original
diameter chords have an endpoint outside the tubes under the displayed
large-diameter and small-error bounds. -/
theorem many_diameter_chords_outside_tubes {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/16) (hprod : 192*tubeAlphabetBudget k*ε ≤ 1)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hDK : 8*tubeAlphabetBudget k ≤ diam (A : Set ℝ²)) :
    let S := A.filter fun p => ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε
    diam (A : Set ℝ²)/4 ≤ ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ) := by
  classical
  let S := A.filter fun p => ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε
  have hc := covered_card_le (S := S) hA hk (Finset.filter_subset _ _) G o hG hε he
    hprod hD hDK (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hs := Finset.card_sdiff_add_card_eq_card (covered_subset A S)
  have hsc : ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ) +
      ((coveredDiameterPairs A S).card : ℝ) = ((Erdos99.diamPairs A).card : ℝ) := by exact_mod_cast hs
  have ht := original_vectors_count hA hn
  rw [card_vectors] at ht
  push_cast at ht
  change diam (A : Set ℝ²)/4 ≤ ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ)
  linarith only [hsc,ht,hc]
end W57.Multigrain
end OptimizerReplay
#eval Lean.versionString

#print axioms W57.Multigrain.eventually_triangle_of_endpoint_tubes
#print axioms W57.Multigrain.many_diameter_chords_outside_tubes
#eval Lean.versionString
