import Mathlib

/- Conditional diagnostic for the Erdős 99 free-family proofs. The six fields of
three ReplayInputs classes give the earlier project results used below as explicit
hypotheses. ReplayTarget is the canonical problem statement viewed as a proposition. -/
set_option linter.unusedSectionVars false
open Set Metric EuclideanGeometry Filter
open scoped Classical Real BigOperators
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos99
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
def FormsEquilateralTriangle (p q r : ℝ²) : Prop :=
  dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
abbrev ReplayTarget : Prop :=
    ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → HasMinDist1 A →
      (IsMinOn (fun B: Finset ℝ² => diam (B : Set ℝ²)) {B : Finset ℝ² | B.card = n ∧ HasMinDist1 B} A) →
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, FormsEquilateralTriangle p q r
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def diam (X : Finset Plane) : ℝ := Metric.diam (X : Set Plane)
end
end Erdos99
namespace E99.ContactMinimal
noncomputable def unitPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card
noncomputable def diamPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card
def TriangleFreeMinimizer (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
def IsContactMinimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  TriangleFreeMinimizer n A ∧ ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
    unitPairs A ≤ unitPairs B ∧ (unitPairs B = unitPairs A → diamPairs A ≤ diamPairs B)
lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, P a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩
theorem exists_isContactMinimal {n : ℕ} (h : ∃ A : Finset ℝ², TriangleFreeMinimizer n A) :
    ∃ A : Finset ℝ², IsContactMinimal n A := by
  obtain ⟨A₁, hA₁, hmin₁⟩ := exists_min_nat (TriangleFreeMinimizer n) unitPairs h
  obtain ⟨A, ⟨hA, hAu⟩, hmin⟩ := exists_min_nat
    (fun B : Finset ℝ² => TriangleFreeMinimizer n B ∧ unitPairs B = unitPairs A₁) diamPairs
    ⟨A₁, hA₁, rfl⟩
  refine ⟨A, hA, fun B hB => ⟨?_, fun hBu => ?_⟩⟩
  · rw [hAu]
    exact hmin₁ B hB
  · exact hmin B ⟨hB, hBu.trans hAu⟩
theorem no_isContactMinimal_iff :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², ¬ IsContactMinimal n A) ↔
      Erdos99.ReplayTarget := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    intro A hcard hA hmin
    by_contra htri
    have htri' : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
        dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
      rintro ⟨p, hp, q, hq, r, hr, h⟩
      exact htri ⟨p, hp, q, hq, r, hr, h⟩
    obtain ⟨B, hB⟩ := exists_isContactMinimal ⟨A, hcard, hA, hmin, htri'⟩
    exact hn B hB
  · intro h
    filter_upwards [h] with n hn
    intro A hA
    obtain ⟨⟨hcard, hmd, hmin, htri⟩, -⟩ := hA
    obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ := hn A hcard hmd hmin
    exact htri ⟨p, hp, q, hq, r, hr, hpqr⟩
end E99.ContactMinimal
open E99.ContactMinimal
namespace E99.Skeleton
noncomputable def skeleton (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ∃ q ∈ A, dist p q = 1)
lemma mem_skeleton {A : Finset ℝ²} {p : ℝ²} :
    p ∈ skeleton A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = 1 :=
  Finset.mem_filter
lemma mem_skeleton_of_dist_eq_one {A : Finset ℝ²} {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
    (hpq : dist p q = 1) : p ∈ skeleton A ∧ q ∈ skeleton A :=
  ⟨mem_skeleton.mpr ⟨hp, q, hq, hpq⟩, mem_skeleton.mpr ⟨hq, p, hp, (dist_comm q p).trans hpq⟩⟩
def IsGap (A : Finset ℝ²) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≠ 1 → 1 + δ ≤ dist p q) ∧
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≠ diam (A : Set ℝ²) →
      dist p q + δ ≤ diam (A : Set ℝ²)
lemma exists_pos_le_of_forall_pos (F : Finset ℝ) (h : ∀ x ∈ F, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F, δ ≤ x := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  · exact ⟨F.min' hne, h _ (F.min'_mem hne), fun x hx => F.min'_le x hx⟩
lemma exists_isGap {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∃ δ : ℝ, IsGap A δ := by
  classical
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_forall_pos
    (((A ×ˢ A).filter (fun z : ℝ² × ℝ² => z.1 ≠ z.2 ∧ dist z.1 z.2 ≠ 1)).image
        (fun z => dist z.1 z.2 - 1) ∪
      ((A ×ˢ A).filter (fun z : ℝ² × ℝ² => dist z.1 z.2 ≠ diam (A : Set ℝ²))).image
        (fun z => diam (A : Set ℝ²) - dist z.1 z.2)) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hzA, hne, h1⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzA
        exact sub_pos.mpr (lt_of_le_of_ne (hsep z.1 hz1 z.2 hz2 hne) (Ne.symm h1))
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hzA, h1⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzA
        exact sub_pos.mpr (lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_coe.mpr hz1) (Finset.mem_coe.mpr hz2)) h1))
  refine ⟨δ, hδ, fun p hp q hq hne h1 => ?_, fun p hp q hq _ h1 => ?_⟩
  · have h := hle (dist p q - 1) (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne, h1⟩, rfl⟩))
    linarith
  · have h := hle (diam (A : Set ℝ²) - dist p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, rfl⟩))
    linarith
end E99.Skeleton
namespace E99.Skeleton
class ReplayInputs : Prop where
  mem_skeleton_of_dist_eq_diam {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
      {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
      p ∈ skeleton A ∧ q ∈ skeleton A
  ehyp_diam_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
      Erdos99.diam (skeleton A) = diam (A : Set ℝ²)
  locking {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) {δ : ℝ} (hδ : IsGap A δ)
      (f : ℝ² → ℝ²) (hf : ∀ p ∈ A, dist (f p) p < δ / 4) :
      ((∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q)) ∧
          ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²)) ↔
        ((∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
          ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
            dist (f p) (f q) = diam (A : Set ℝ²))
  locking_addendum {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) {δ : ℝ}
      (hδ : IsGap A δ) (f : ℝ² → ℝ²) (hf : ∀ p ∈ A, dist (f p) p < δ / 4)
      (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
      (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²)) :
      (∀ p ∈ A, ∀ q ∈ A, (dist (f p) (f q) = 1 ↔ dist p q = 1)) ∧
        (∀ p ∈ A, ∀ q ∈ A,
          (dist (f p) (f q) = diam (A : Set ℝ²) ↔ dist p q = diam (A : Set ℝ²))) ∧
        diam ((A.image f : Finset ℝ²) : Set ℝ²) = diam (A : Set ℝ²) ∧
        IsContactMinimal n (A.image f)
export ReplayInputs (mem_skeleton_of_dist_eq_diam ehyp_diam_skeleton locking locking_addendum)
end E99.Skeleton
open E99.Skeleton
namespace E99.Reduction
class ReplayInputs : Prop where
  exists_forall_lt_of_isContactMinimal :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsContactMinimal n A →
        (A.card : ℝ) + 19 * Erdos99.diam (skeleton A) <
          ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2
export ReplayInputs (exists_forall_lt_of_isContactMinimal)
end E99.Reduction
namespace W57.LatticeThreshold
noncomputable abbrev κ : ℝ := Real.pi / (2 * Real.sqrt 3)
end W57.LatticeThreshold
namespace W57.LatticeThreshold
class ReplayInputs : Prop where
  minimum_count {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
      (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
      κ * diam (A : Set ℝ²) ^ 2 + 1 ≤ (A.card : ℝ)
export ReplayInputs (minimum_count)
end W57.LatticeThreshold
section FreeReplay
variable [skeletonInputs : E99.Skeleton.ReplayInputs] [reductionInputs : E99.Reduction.ReplayInputs]
variable [countInputs : W57.LatticeThreshold.ReplayInputs]
include skeletonInputs reductionInputs countInputs
/-! Independent perturbations of the free sites of a contact-minimal
triangle-free optimizer of Erdős 99. The gap, locking, and skeleton theorems
come from the pinned FP19 development. -/

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton
open scoped Classical

namespace W57.FreeFamily

/-- Each free site is assigned any point in its own open disk. -/
abbrev Choices (A : Finset ℝ²) (r : ℝ) :=
  (p : ↥(A \ skeleton A)) → ↥(Metric.ball (p : ℝ²) r)

noncomputable def move (A : Finset ℝ²) {r : ℝ} (u : Choices A r) (p : ℝ²) : ℝ² :=
  if h : p ∈ A \ skeleton A then (u ⟨p,h⟩).val else p

noncomputable def realization (A : Finset ℝ²) {r : ℝ} (u : Choices A r) : Finset ℝ² :=
  A.image (move A u)

private theorem move_fixed {A : Finset ℝ²} {r : ℝ} (u : Choices A r)
    {p : ℝ²} (hp : p ∈ skeleton A) : move A u p = p := by
  have h : p ∉ A \ skeleton A := fun h => (Finset.mem_sdiff.mp h).2 hp
  simp [move,h]

private theorem move_close {A : Finset ℝ²} {r : ℝ} (hr : 0 < r) (u : Choices A r)
    (p : ℝ²) : dist (move A u p) p < r := by
  by_cases h : p ∈ A \ skeleton A
  · simpa only [move, dif_pos h] using Metric.mem_ball.mp (u ⟨p,h⟩).property
  · simpa [move,h] using hr

/-- Equality of the unlabeled output sets determines every choice of site.
Indeed if two images coincide, every point in the first has some partner in
the second. A partner from a different original site would violate separation. -/
theorem realization_injective {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    {r : ℝ} (hr : 0 < r) (hsmall : 2 * r ≤ 1) :
    Function.Injective (realization A (r := r)) := by
  intro u v huv
  funext p
  have hp : (p : ℝ²) ∈ A := (Finset.mem_sdiff.mp p.property).1
  have hm : move A u p ∈ realization A u := by
    exact Finset.mem_image_of_mem _ hp
  rw [huv] at hm
  obtain ⟨q,hq,hmatch⟩ := Finset.mem_image.mp hm
  have he : (p : ℝ²) = q := by
    by_contra hne
    have hs := hA.1 p hp q hq hne
    have h₁ := move_close hr u p
    have h₂ := move_close hr v q
    have ht := dist_triangle (p : ℝ²) (move A u p) q
    rw [hmatch] at h₂
    rw [dist_comm (p : ℝ²) (move A u p)] at ht
    linarith
  subst q
  apply Subtype.ext
  simpa only [move, dif_pos p.property] using hmatch.symm

/-- One radius works for the full Cartesian product of disks, including
simultaneous changes to every isolated site. Each image is a global
contact-minimal triangle-free optimizer with the same diameter. -/
theorem product_neighborhood {A : Finset ℝ²} {n : ℕ} (hA : IsContactMinimal n A) :
    ∃ r : ℝ, 0 < r ∧ Function.Injective (realization A (r := r)) ∧
      ∀ u : Choices A r, IsContactMinimal n (realization A u) ∧
        diam (realization A u : Set ℝ²) = diam (A : Set ℝ²) := by
  obtain ⟨δ,hδ⟩ := exists_isGap hA.1.2.1.1
  let r : ℝ := min (δ / 4) (1 / 2)
  have hr : 0 < r := lt_min (by linarith only [hδ.1]) (by norm_num)
  have hsmall : 2 * r ≤ 1 := by
    dsimp [r]
    linarith only [min_le_right (δ / 4) (1 / 2 : ℝ)]
  refine ⟨r,hr,realization_injective hA.1.2.1 hr hsmall,?_⟩
  intro u
  have hclose (p : ℝ²) (_ : p ∈ A) : dist (move A u p) p < δ / 4 :=
    (move_close hr u p).trans_le (min_le_left _ _)
  have hact := (locking hA hδ (move A u) hclose).mpr
    ⟨fun p hp q hq h => by
      obtain ⟨hp',hq'⟩ := mem_skeleton_of_dist_eq_one hp hq h
      simpa only [move_fixed u hp', move_fixed u hq'] using h,
     fun p hp q hq h => by
      obtain ⟨hp',hq'⟩ := mem_skeleton_of_dist_eq_diam hA hp hq h
      simpa only [move_fixed u hp', move_fixed u hq'] using h⟩
  obtain ⟨_,_,hd,hopt⟩ := locking_addendum hA hδ (move A u) hclose hact.1 hact.2
  exact ⟨hopt,hd⟩

/-- At every sufficiently large cardinality admitting a triangle-free
optimizer, the injective family has more than 19D+1 free planar coordinates.
This quantifies over every starting counterexample and retains its diameter. -/
theorem eventually_many_free_disks :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
      ∃ B : Finset ℝ², IsContactMinimal n B ∧
        diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
        19 * diam (A : Set ℝ²) + 1 < ((B \ skeleton B).card : ℝ) ∧
        ∃ r : ℝ, 0 < r ∧ Function.Injective (realization B (r := r)) ∧
          ∀ u : Choices B r, IsContactMinimal n (realization B u) ∧
            diam (realization B u : Set ℝ²) = diam (A : Set ℝ²) := by
  obtain ⟨N,hN⟩ := E99.Reduction.exists_forall_lt_of_isContactMinimal
  refine ⟨N,?_⟩
  intro n hn A hA
  obtain ⟨B,hB⟩ := exists_isContactMinimal ⟨A,hA⟩
  have hBA : diam (B : Set ℝ²) = diam (A : Set ℝ²) :=
    le_antisymm (hB.1.2.2.1 ⟨hA.1,hA.2.1⟩) (hA.2.2.1 ⟨hB.1.1,hB.1.2.1⟩)
  have hgap := hN n hn B hB
  rw [ehyp_diam_skeleton hB] at hgap
  have hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = B.card ∧ Erdos99.HasMinDist1 C} B := by
    rw [hB.1.1]
    exact hB.1.2.2.1
  have hcount := W57.LatticeThreshold.minimum_count hB.1.2.1 hmin
  change Real.pi / (2 * Real.sqrt 3) * diam (B : Set ℝ²) ^ 2 + 1 ≤ (B.card : ℝ) at hcount
  change (B.card : ℝ) + 19 * diam (B : Set ℝ²) <
    ((B \ skeleton B).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * diam (B : Set ℝ²) ^ 2 at hgap
  obtain ⟨r,hr,hinj,hfam⟩ := product_neighborhood hB
  refine ⟨B,hB,hBA,?_,r,hr,hinj,?_⟩
  · rw [← hBA]
    linarith only [hcount,hgap]
  · intro u
    exact ⟨(hfam u).1,(hfam u).2.trans hBA⟩

#print axioms product_neighborhood
#print axioms eventually_many_free_disks

end W57.FreeFamily
/-! Finite lists of congruence classes cannot exhaust the triangle-free
optimizers at a sufficiently large cardinality where one exists. A new
distance to a fixed anchor distinguishes the new configuration from the
entire proposed list, including reflections and arbitrary relabelings. -/

open Set Metric EuclideanGeometry Filter
open E99.ContactMinimal E99.Skeleton
open scoped Classical

namespace W57.FreeFamily

private theorem radial_target {a p : ℝ²} (hne : p ≠ a) {r : ℝ} (hr : 0 < r)
    (bad : Finset ℝ) : ∃ w : ℝ², dist w p < r ∧ dist w a ∉ bad := by
  let d := dist p a
  have hd : 0 < d := dist_pos.mpr hne
  have hnorm : ‖p - a‖ = d := (dist_eq_norm p a).symm
  obtain ⟨s,hs,hbad⟩ := (Set.Ioo_infinite (show d < d + r by linarith)).exists_notMem_finset bad
  have hslo : d < s := hs.1
  have hshi : s < d + r := hs.2
  let m := (s - d) / d
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hslo.le) hd.le
  have hmd : m * d = s - d := div_mul_cancel₀ _ hd.ne'
  let w := p + m • (p - a)
  have hwp : w - p = m • (p - a) := by dsimp [w]; abel
  have hwa : w - a = (1 + m) • (p - a) := by
    dsimp [w]
    rw [add_smul, one_smul]
    abel
  have hpos : 0 ≤ 1 + m := by linarith
  refine ⟨w,?_,?_⟩
  · rw [dist_eq_norm,hwp,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hnorm,hmd]
    linarith
  · have hh : dist w a = s := by
      rw [dist_eq_norm,hwa,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,hnorm,add_mul,one_mul,hmd]
      ring
    rwa [hh]

/-- For every sufficiently large n with a triangle-free optimizer and every
finite list of configurations, there exists a same-diameter triangle-free
optimizer incongruent to every listed configuration. -/
theorem eventually_avoids_congruence_list :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
      ∀ L : Finset (Finset ℝ²), ∃ B : Finset ℝ², IsContactMinimal n B ∧
        diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
        ∀ C ∈ L, ∀ e : ℝ² ≃ᵢ ℝ², B.image e ≠ C := by
  classical
  obtain ⟨N,hN⟩ := eventually_many_free_disks
  refine ⟨N,?_⟩
  intro n hn A hA L
  obtain ⟨B,hB,_,hcount,r,hr,_,hall⟩ := hN n hn A hA
  have hpos : 0 < ((B \ skeleton B).card : ℝ) := by
    linarith only [hcount,show 0 ≤ diam (A : Set ℝ²) from diam_nonneg]
  have hc : 0 < (B \ skeleton B).card := by exact_mod_cast hpos
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨a,ha,b,hb,hab⟩ := hB.1.2.1.2
  have haS := (mem_skeleton_of_dist_eq_one ha hb hab).1
  have hap : a ∉ B \ skeleton B := fun h => (Finset.mem_sdiff.mp h).2 haS
  have hne : p ≠ a := fun e => hap (e ▸ hp)
  let bad : Finset ℝ := L.biUnion fun C => (C.product C).image (fun z => dist z.1 z.2)
  obtain ⟨w,hw,hbad⟩ := radial_target hne hr bad
  let u : Choices B r := fun q => ⟨if (q : ℝ²) = p then w else q.val, by
    by_cases h : (q : ℝ²) = p
    · simpa [h, Metric.mem_ball] using hw
    · simpa [h,Metric.mem_ball] using hr⟩
  have hmove : move B u p = w := by simp [move,hp,u]
  have hanchor : move B u a = a := by simp [move,hap]
  have hwB : w ∈ realization B u := by
    have h := Finset.mem_image_of_mem (move B u) (Finset.mem_sdiff.mp hp).1
    simpa only [realization,hmove] using h
  have haB : a ∈ realization B u := by
    have h := Finset.mem_image_of_mem (move B u) ha
    simpa only [realization,hanchor] using h
  exact ⟨realization B u,(hall u).1,(hall u).2,fun C hC e he => by
    have hwe : e w ∈ C := he ▸ Finset.mem_image_of_mem e hwB
    have hae : e a ∈ C := he ▸ Finset.mem_image_of_mem e haB
    have hdist : dist (e w) (e a) ∈ bad := Finset.mem_biUnion.mpr
      ⟨C,hC,Finset.mem_image.mpr ⟨(e w,e a),Finset.mem_product.mpr ⟨hwe,hae⟩,rfl⟩⟩
    exact hbad (by rwa [e.dist_eq] at hdist)⟩

/-- A finite list covers the congruence classes of all triangle-free
optimizers. An empty list is allowed. -/
def FiniteTriangleFreeClasses (n : ℕ) : Prop :=
  ∃ L : Finset (Finset ℝ²), ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
    ∃ C ∈ L, ∃ e : ℝ² ≃ᵢ ℝ², B.image e = C

/-- The exact upstream target is equivalent to eventual finiteness of the
triangle-free optimizer classes modulo all Euclidean isometries. -/
theorem target_iff_eventually_finite_classes :
    (Erdos99.ReplayTarget) ↔ ∀ᶠ n : ℕ in atTop, FiniteTriangleFreeClasses n := by
  constructor
  · intro htarget
    have hnone := no_isContactMinimal_iff.mpr htarget
    filter_upwards [hnone] with n hn
    refine ⟨∅,?_⟩
    intro B hB
    obtain ⟨A,hA⟩ := exists_isContactMinimal ⟨B,hB⟩
    exact (hn A hA).elim
  · intro hfinite
    apply no_isContactMinimal_iff.mp
    obtain ⟨N,hN⟩ := eventually_avoids_congruence_list
    filter_upwards [hfinite,Filter.eventually_ge_atTop N] with n hn hlarge
    intro A hA
    obtain ⟨L,hcov⟩ := hn
    obtain ⟨B,hB,_,havoid⟩ := hN n hlarge A hA.1 L
    obtain ⟨C,hC,e,he⟩ := hcov B hB.1
    exact havoid C hC e he

#print axioms target_iff_eventually_finite_classes

end W57.FreeFamily
namespace E99.Skeleton
lemma skeleton_subset (A : Finset ℝ²) : skeleton A ⊆ A :=
  Finset.filter_subset _ _
end E99.Skeleton
namespace Erdos99
noncomputable section
def unitEdges (X : Finset Plane) : Finset (Sym2 Plane) :=
  ((X ×ˢ X).filter (fun p => dist p.1 p.2 = 1)).image (fun p => s(p.1, p.2))
lemma mem_unitEdges {X : Finset Plane} {a b : Plane} :
    s(a, b) ∈ unitEdges X ↔ a ∈ X ∧ b ∈ X ∧ dist a b = 1 := by
  unfold unitEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, by rw [dist_comm]; exact hxy⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
end
end Erdos99
/-! First-contact extensions of triangle-free diameter minimizers. -/

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton
open scoped Classical InnerProductSpace

namespace W57.ContactExtension

/-- Slide toward a nearest neighbor q until it is at distance one. Every other
old point at least as far from p as q is then strictly farther than one. -/
theorem nearest_slide {p q : ℝ²} (hm : 1 < dist p q) :
    ∃ x ∈ segment ℝ p q, dist x q = 1 ∧
      ∀ r : ℝ², q ≠ r → dist p q ≤ dist p r → 1 < dist x r := by
  let t := (dist p q)⁻¹
  have hd : 0 < dist p q := lt_trans zero_lt_one hm
  have ht : 0 < t := inv_pos.mpr hd
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hm
  let x := q + t • (p - q)
  have hxq : x - q = t • (p - q) := by dsimp [x]; abel
  have hunit : dist x q = 1 := by
    rw [dist_eq_norm,hxq,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm p q]
    exact inv_mul_cancel₀ hd.ne'
  refine ⟨x,⟨t,1-t,ht.le,sub_nonneg.mpr ht1.le,by ring,?_⟩,hunit,?_⟩
  · dsimp [x]
    module
  · intro r hqr hpr
    have hxr : x - r = (q-r) + t • (p-q) := by dsimp [x]; abel
    have hsub : p-r = (q-r) + (p-q) := by abel
    have hid : dist x r ^ 2 - dist x q ^ 2 =
        t * (dist p r ^ 2 - dist p q ^ 2) + (1-t) * dist q r ^ 2 := by
      simp only [dist_eq_norm,hxr,hxq,hsub,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht,inner_smul_right]
      ring
    have hfirst := mul_nonneg ht.le (sub_nonneg.mpr
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hpr))
    have hsecond := mul_pos (sub_pos.mpr ht1) (sq_pos_of_ne_zero (dist_pos.mpr hqr).ne')
    rw [hunit,one_pow] at hid
    apply (sq_lt_sq₀ zero_le_one dist_nonneg).mp
    linarith

set_option maxHeartbeats 1600000 in
/-- Replace one isolated site by a point with exactly one old unit neighbor. The
old skeleton stays in place and strictly enlarges, with the same optimum diameter. -/
theorem extend_isolated_data {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊂ skeleton B ∧
      ∃ x q : ℝ², B = insert x (A.erase p) ∧ x ∉ A ∧ q ∈ A.erase p ∧ dist x q = 1 ∧
        ∀ r ∈ B, dist x r = 1 → r = q := by
  classical
  let C := A.erase p
  have hpunit (z : ℝ²) (hz : z ∈ A) : dist p z ≠ 1 :=
    fun h => hfree (mem_skeleton.mpr ⟨hp,z,hz,h⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := hA.2.1.2
  have hap : a ≠ p := by rintro rfl; exact hpunit b hb hab
  have hCne : C.Nonempty := ⟨a,Finset.mem_erase.mpr ⟨hap,ha⟩⟩
  obtain ⟨q,hq,hminq⟩ := Finset.exists_min_image C (dist p) hCne
  have hqA := (Finset.mem_erase.mp hq).2
  have hm : 1 < dist p q := lt_of_le_of_ne
    (hA.2.1.1 p hp q hqA (Finset.mem_erase.mp hq).1.symm) (hpunit q hqA).symm
  obtain ⟨x,hseg,hxq,hstrict⟩ := nearest_slide hm
  have hxsep (r : ℝ²) (hr : r ∈ C) : 1 ≤ dist x r := by
    by_cases he : q = r
    · rw [← he,hxq]
    · exact (hstrict r he (hminq r hr)).le
  have hxC : x ∉ C := by
    intro h
    have hsep := hxsep x h
    rw [dist_self] at hsep
    linarith
  let B := insert x C
  have hxB : x ∈ B := Finset.mem_insert_self _ _
  have hCB : C ⊆ B := Finset.subset_insert _ _
  have hCA : C ⊆ A := Finset.erase_subset _ _
  have hcard : B.card = n := by
    rw [show B = insert x C from rfl,Finset.card_insert_of_notMem hxC]
    exact (Finset.card_erase_add_one hp).trans hA.1
  have hsep (u : ℝ²) (hu : u ∈ B) (v : ℝ²) (hv : v ∈ B) (hne : u ≠ v) :
      1 ≤ dist u v := by
    by_cases hux : u = x
    · have hvx : v ≠ x := fun hvx => hne (hux.trans hvx.symm)
      rw [hux]
      exact hxsep v ((Finset.mem_insert.mp hv).resolve_left hvx)
    · have huC := (Finset.mem_insert.mp hu).resolve_left hux
      by_cases hvx : v = x
      · rw [hvx,dist_comm]
        exact hxsep u huC
      · exact hA.2.1.1 u (hCA huC) v (hCA ((Finset.mem_insert.mp hv).resolve_left hvx)) hne
  have hmd : Erdos99.HasMinDist1 B := ⟨hsep,x,hxB,q,hCB hq,hxq⟩
  have hxd (r : ℝ²) (hr : r ∈ C) : dist x r ≤ diam (A : Set ℝ²) :=
    (convex_closedBall r _).segment_subset
      (Metric.mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hp (hCA hr)))
      (Metric.mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hqA (hCA hr))) hseg
  have hle : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²) := by
    apply diam_le_of_forall_dist_le diam_nonneg
    intro u hu v hv
    by_cases hux : u = x
    · rw [hux]
      by_cases hvx : v = x
      · rw [hvx,dist_self]
        exact diam_nonneg
      · exact hxd v ((Finset.mem_insert.mp hv).resolve_left hvx)
    · have huC := (Finset.mem_insert.mp hu).resolve_left hux
      by_cases hvx : v = x
      · rw [hvx,dist_comm]
        exact hxd u huC
      · exact dist_le_diam_of_mem A.finite_toSet.isBounded (hCA huC)
          (hCA ((Finset.mem_insert.mp hv).resolve_left hvx))
  have heq := le_antisymm hle (hA.2.2.1 ⟨hcard,hmd⟩)
  have huniq (r : ℝ²) (hr : r ∈ B) (hrx : dist x r = 1) : r = q := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [dist_self] at hrx
      norm_num at hrx
    · by_contra h
      exact (hstrict r (Ne.symm h) (hminq r hr)).ne' hrx
  have htri : ¬ ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B,
      dist u v = 1 ∧ dist v w = 1 ∧ dist u w = 1 := by
    rintro ⟨u,hu,v,hv,w,hw,huv,hvw,huw⟩
    have hne {y z : ℝ²} (h : dist y z = 1) : y ≠ z := by rintro rfl; simpa using h
    by_cases hux : u = x
    · subst u
      exact hne hvw ((huniq v hv huv).trans (huniq w hw huw).symm)
    by_cases hvx : v = x
    · subst v
      exact hne huw ((huniq u hu ((dist_comm _ _).trans huv)).trans (huniq w hw hvw).symm)
    by_cases hwx : w = x
    · subst w
      exact hne huv ((huniq u hu ((dist_comm _ _).trans huw)).trans
        (huniq v hv ((dist_comm _ _).trans hvw)).symm)
    exact hA.2.2.2 ⟨u,hCA ((Finset.mem_insert.mp hu).resolve_left hux),
      v,hCA ((Finset.mem_insert.mp hv).resolve_left hvx),
      w,hCA ((Finset.mem_insert.mp hw).resolve_left hwx),huv,hvw,huw⟩
  have hold (r : ℝ²) (hr : r ∈ skeleton A) : r ∈ B :=
    hCB (Finset.mem_erase.mpr ⟨fun he => hfree (he ▸ hr),skeleton_subset A hr⟩)
  have hsub : skeleton A ⊆ skeleton B := by
    intro r hr
    obtain ⟨hra,z,hz,hrz⟩ := mem_skeleton.mp hr
    exact mem_skeleton.mpr ⟨hold r hr,z,hold z (mem_skeleton_of_dist_eq_one hra hz hrz).2,hrz⟩
  have hxA : x ∉ A := by
    intro h
    by_cases hxp : x = p
    · exact hpunit q hqA (hxp ▸ hxq)
    · exact hxC (Finset.mem_erase.mpr ⟨hxp,h⟩)
  refine ⟨B,⟨hcard,hmd,?_,htri⟩,heq,⟨hsub,?_⟩,x,q,rfl,hxA,hq,hxq,huniq⟩
  · intro T hT
    exact heq.le.trans (hA.2.2.1 hT)
  · intro hrev
    exact hxA (skeleton_subset A (hrev (mem_skeleton.mpr ⟨hxB,q,hCB hq,hxq⟩)))

/-- One isolated-site slide strictly grows the skeleton while retaining the optimum. -/
theorem extend_isolated {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊂ skeleton B := by
  obtain ⟨B,hB,heq,hgrow,_⟩ := extend_isolated_data hA hp hfree
  exact ⟨B,hB,heq,hgrow⟩

/-- Every triangle-free diameter minimizer extends at the same cardinality and
diameter to a triangle-free minimizer whose every site has a unit neighbor.
All sites of the initial unit-contact graph remain fixed. -/
theorem exists_full_contact {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧ skeleton B = B := by
  classical
  let P (B : Finset ℝ²) := TriangleFreeMinimizer n B ∧
    diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B
  obtain ⟨B,hB,hmin⟩ := exists_min_nat P (fun B => n - (skeleton B).card)
    ⟨A,hA,rfl,Finset.Subset.rfl⟩
  obtain ⟨hb,hdiam,hsub⟩ := hB
  refine ⟨B,hb,hdiam,hsub,Finset.Subset.antisymm (skeleton_subset _) ?_⟩
  intro p hp
  by_contra hfree
  obtain ⟨C,hc,hcd,hgrow⟩ := extend_isolated hb hp hfree
  have hm := hmin C ⟨hc,hcd.trans hdiam,hsub.trans hgrow.1⟩
  have hlt := Finset.card_lt_card hgrow
  have hbound := Finset.card_le_card (skeleton_subset C)
  rw [hc.1] at hbound
  omega

#print axioms nearest_slide
#print axioms extend_isolated
#print axioms exists_full_contact

end W57.ContactExtension
/-! Integer intervals of unit-contact counts among triangle-free global minimizers. -/

open Set Metric
open E99.ContactMinimal E99.Skeleton Erdos99
open scoped Classical

namespace W57.ContactExtension

set_option maxHeartbeats 1000000 in
/-- One slide creates exactly one new unordered unit pair and activates at most two sites. -/
theorem contact_count_step {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧
      (unitEdges B).card = (unitEdges A).card + 1 ∧
      (skeleton B).card ≤ (skeleton A).card + 2 := by
  classical
  obtain ⟨B,hB,hD,hgrow,x,q,hform,hfresh,hq,hxq,hu⟩ := extend_isolated_data hA hp hfree
  have hxB : x ∈ B := hform ▸ Finset.mem_insert_self _ _
  have hqB : q ∈ B := hform ▸ Finset.mem_insert_of_mem hq
  have hold (r : ℝ²) (hr : r ∈ B) (hne : r ≠ x) : r ∈ A := by
    rw [hform] at hr
    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hr).resolve_left hne)).2
  have hnew (u v : ℝ²) (he : s(u,v) ∈ unitEdges B) :
      s(u,v) = s(x,q) ∨ s(u,v) ∈ unitEdges A := by
    obtain ⟨huB,hvB,hd⟩ := Erdos99.mem_unitEdges.mp he
    by_cases hux : u = x
    · exact Or.inl (Sym2.eq_iff.mpr (Or.inl ⟨hux,hu v hvB (hux ▸ hd)⟩))
    by_cases hvx : v = x
    · have hxv : dist x u = 1 := (dist_comm _ _).trans (hvx ▸ hd)
      exact Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨hu u huB hxv,hvx⟩))
    · exact Or.inr (Erdos99.mem_unitEdges.mpr ⟨hold _ huB hux,hold _ hvB hvx,hd⟩)
  have hgraph : unitEdges B = insert s(x,q) (unitEdges A) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_insert]
      constructor
      · exact hnew u v
      · rintro (he | he)
        · rw [he]
          exact Erdos99.mem_unitEdges.mpr ⟨hxB,hqB,hxq⟩
        · obtain ⟨hau,hav,hd⟩ := Erdos99.mem_unitEdges.mp he
          obtain ⟨hus,hvs⟩ := mem_skeleton_of_dist_eq_one hau hav hd
          exact Erdos99.mem_unitEdges.mpr
            ⟨skeleton_subset B (hgrow.1 hus),skeleton_subset B (hgrow.1 hvs),hd⟩
  have hsk : skeleton B ⊆ insert x (insert q (skeleton A)) := by
    intro u huB
    obtain ⟨huB,v,hvB,hd⟩ := mem_skeleton.mp huB
    rcases hnew u v (Erdos99.mem_unitEdges.mpr ⟨huB,hvB,hd⟩) with he | he
    · rcases Sym2.eq_iff.mp he with he | he
      · exact Finset.mem_insert.mpr (Or.inl he.1)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl he.1))
    · obtain ⟨hau,hav,hunit⟩ := Erdos99.mem_unitEdges.mp he
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((mem_skeleton_of_dist_eq_one hau hav hunit).1))
  refine ⟨B,hB,hD,hgrow.1,?_,?_⟩
  · rw [hgraph,Finset.card_insert_of_notMem (fun he => hfresh (Erdos99.mem_unitEdges.mp he).1)]
  · have h₁ := Finset.card_le_card hsk
    have h₂ := Finset.card_insert_le x (insert q (skeleton A))
    have h₃ := Finset.card_insert_le q (skeleton A)
    omega

/-- From f initially isolated sites, every contact count from the starting count through
the starting count plus ceil(f/2) occurs, at the same diameter and cardinality. -/
theorem contact_count_interval {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A)
    (j : ℕ) (hj : j ≤ (A.card - (skeleton A).card + 1) / 2) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧
      (unitEdges B).card = (unitEdges A).card + j := by
  classical
  induction j generalizing A with
  | zero => exact ⟨A,hA,rfl,Finset.Subset.rfl,by omega⟩
  | succ j ih =>
    have hlt : (skeleton A).card < A.card := by omega
    obtain ⟨p,hp,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨B,hB,hD,hkeep,hcount,hgrow⟩ := contact_count_step hA hp hf
    have hc : B.card = A.card := hB.1.trans hA.1.symm
    have hremain : j ≤ (B.card - (skeleton B).card + 1) / 2 := by omega
    obtain ⟨C,hC,hCD,hBC,hcountC⟩ := ih hB hremain
    exact ⟨C,hC,hCD.trans hD,hkeep.trans hBC,by omega⟩

/-- At every sufficiently large counterexample cardinality, a consecutive interval of
contact counts has length ell+1 with 2 ell > 19 D+1, all at the same global optimum. -/
theorem eventually_long_contact_interval :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
      ∃ m ℓ : ℕ, 19 * Metric.diam (A : Set ℝ²) + 1 < 2 * (ℓ : ℝ) ∧
        ∀ j ≤ ℓ, ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
          Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧
          (unitEdges B).card = m + j := by
  obtain ⟨N,hN⟩ := W57.FreeFamily.eventually_many_free_disks
  refine ⟨N,?_⟩
  intro n hn A hA
  obtain ⟨C,hC,hD,hfree,_⟩ := hN n hn A hA
  let f := C.card - (skeleton C).card
  let ℓ := (f+1)/2
  have hcast : (f : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have h : f ≤ 2 * ℓ := by dsimp [ℓ]; omega
    exact_mod_cast h
  rw [Finset.card_sdiff_of_subset (skeleton_subset C)] at hfree
  refine ⟨(unitEdges C).card,ℓ,lt_of_lt_of_le hfree hcast,?_⟩
  intro j hj
  obtain ⟨B,hB,hBD,_,hc⟩ := contact_count_interval hC.1 j hj
  exact ⟨B,hB,hBD.trans hD,hc⟩

/-- Covering all realized contact counts at n by at most (19D+3)/2 integers
eventually is equivalent to the canonical triangle conclusion. -/
theorem target_iff_eventually_few_counts :
    (Erdos99.ReplayTarget) ↔ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
        ∃ L : Finset ℕ, 2 * (L.card : ℝ) ≤ 19 * Metric.diam (A : Set ℝ²) + 3 ∧
          ∀ B : Finset ℝ², TriangleFreeMinimizer n B → (unitEdges B).card ∈ L := by
  constructor
  · intro htarget
    have hnone := no_isContactMinimal_iff.mpr htarget
    filter_upwards [hnone] with n hn
    intro A hA
    obtain ⟨B,hB⟩ := exists_isContactMinimal ⟨A,hA⟩
    exact (hn B hB).elim
  · intro hsmall
    apply no_isContactMinimal_iff.mp
    obtain ⟨N,hN⟩ := eventually_long_contact_interval
    filter_upwards [hsmall,Filter.eventually_ge_atTop N] with n hn hlarge
    intro A hA
    obtain ⟨m,ℓ,hℓ,hinterval⟩ := hN n hlarge A hA.1
    obtain ⟨L,hcap,hcover⟩ := hn A hA.1
    let I := (Finset.range (ℓ+1)).image (fun j => m+j)
    have hsub : I ⊆ L := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨B,hB,_,he⟩ := hinterval j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact he ▸ hcover B hB
    have hinj : Function.Injective (fun j : ℕ => m+j) := fun _ _ he => Nat.add_left_cancel he
    have hc := Finset.card_le_card hsub
    rw [show I = (Finset.range (ℓ+1)).image (fun j => m+j) from rfl,
      Finset.card_image_of_injective _ hinj,Finset.card_range] at hc
    have hcr : (ℓ : ℝ) + 1 ≤ (L.card : ℝ) := by exact_mod_cast hc
    linarith

#print axioms contact_count_step
#print axioms contact_count_interval
#print axioms eventually_long_contact_interval
#print axioms target_iff_eventually_few_counts

end W57.ContactExtension
end FreeReplay
#eval Lean.versionString
