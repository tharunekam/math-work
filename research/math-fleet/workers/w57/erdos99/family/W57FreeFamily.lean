import Reduction.Main
import W57LatticeThreshold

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
