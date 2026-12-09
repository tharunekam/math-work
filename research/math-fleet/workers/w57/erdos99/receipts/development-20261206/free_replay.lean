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
end FreeReplay
#eval Lean.versionString
