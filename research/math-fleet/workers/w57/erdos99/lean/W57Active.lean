import SkeletonChain.ContactMinimal

/-! Choosing a triangle-free diameter optimizer while retaining the labels of
its original unit pairs and diametral pairs. The finite minimization and the
preservation lemma use the transfer theorem of the pinned FP19 development. -/

open Set Metric EuclideanGeometry
open scoped Classical
open E99.ContactMinimal

namespace W57.Active

/-- An injective relabelling of A onto B keeps the diameter and creates
neither a unit pair nor a diametral pair. -/
def Dominates (A B : Finset ℝ²) : Prop :=
  ∃ f : ℝ² → ℝ², A.image f = B ∧ Set.InjOn f (A : Set ℝ²) ∧
    diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (B : Set ℝ²) →
      dist p q = diam (A : Set ℝ²))

theorem Dominates.refl (A : Finset ℝ²) : Dominates A A := by
  exact ⟨id, by simp, fun _ _ _ _ h => h, rfl,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem Dominates.trans {A B C : Finset ℝ²} (hab : Dominates A B)
    (hbc : Dominates B C) : Dominates A C := by
  obtain ⟨f,hf,hfi,hDab,hUab,hTab⟩ := hab
  obtain ⟨g,hg,hgi,hDbc,hUbc,hTbc⟩ := hbc
  have hmem {p : ℝ²} (hp : p ∈ A) : f p ∈ B := hf ▸ Finset.mem_image_of_mem f hp
  refine ⟨g ∘ f, ?_, ?_, hDbc.trans hDab, ?_, ?_⟩
  · calc
      A.image (g ∘ f) = (A.image f).image g := by rw [Finset.image_image]
      _ = C := by rw [hf, hg]
  · intro p hp q hq he
    exact hfi hp hq (hgi (hmem hp) (hmem hq) he)
  · intro p hp q hq he
    exact hUab p hp q hq (hUbc _ (hmem hp) _ (hmem hq) he)
  · intro p hp q hq he
    exact hTab p hp q hq (hTbc _ (hmem hp) _ (hmem hq) he)

/-- Minimal total active-pair count within the hereditary family of
same-size global triangle-free optimizers with nested active label sets. -/
def IsMinimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  TriangleFreeMinimizer n A ∧ ∀ B : Finset ℝ², TriangleFreeMinimizer n B → Dominates A B →
    unitPairs A + diamPairs A ≤ unitPairs B + diamPairs B

/-- Hereditary descent starts from the given optimizer itself. -/
theorem exists_minimal {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², Dominates A B ∧ IsMinimal n B := by
  let P (B : Finset ℝ²) := TriangleFreeMinimizer n B ∧ Dominates A B
  obtain ⟨B, ⟨hB,hAB⟩, hm⟩ := exists_min_nat P (fun C => unitPairs C + diamPairs C)
    ⟨A, hA, Dominates.refl A⟩
  exact ⟨B,hAB,hB,fun C hC hBC => hm C ⟨hC,hAB.trans hBC⟩⟩

/-- The hypotheses used throughout the perturbation argument yield an
explicit domination witness for the image. -/
theorem dominates_image {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A)
    (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    Dominates A (A.image f) := by
  have hd := (hA.image f hsep hunit hle hdiam).2.1
  refine ⟨f,rfl,?_,hd,hunit,fun p hp q hq he => hdiam p hp q hq (he.trans hd)⟩
  intro p hp q hq he
  by_contra hne
  have h := hsep p hp q hq hne
  rw [he, dist_self] at h
  linarith

/-- A feasible relabelling of a minimal configuration preserves each unit
and diameter pair exactly. This has the same motion hypotheses as the
earlier global contact-minimization lemma. -/
theorem IsMinimal.contacts_preserved {n : ℕ} {A : Finset ℝ²} (hA : IsMinimal n A)
    (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      dist (f p) (f q) = diam (A : Set ℝ²)) := by
  obtain ⟨hB, _, hU, hUk, hT, hTk⟩ := hA.1.image f hsep hunit hle hdiam
  have hs := hA.2 _ hB (dominates_image hA.1 f hsep hunit hle hdiam)
  exact ⟨hUk (by omega),hTk (by omega)⟩

/-- The perturbed optimizer itself is hereditary-minimal, and its two
active-pair counts agree individually. -/
theorem isMinimal_image {n : ℕ} {A : Finset ℝ²} (hA : IsMinimal n A)
    (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    IsMinimal n (A.image f) ∧ unitPairs (A.image f) = unitPairs A ∧
      diamPairs (A.image f) = diamPairs A := by
  obtain ⟨hB, _, hU, _, hT, _⟩ := hA.1.image f hsep hunit hle hdiam
  have hd := dominates_image hA.1 f hsep hunit hle hdiam
  have hs := hA.2 _ hB hd
  have heU : unitPairs (A.image f) = unitPairs A := by omega
  have heT : diamPairs (A.image f) = diamPairs A := by omega
  refine ⟨⟨hB,?_⟩,heU,heT⟩
  intro C hC hBC
  rw [heU,heT]
  exact hA.2 C hC (hd.trans hBC)

#print axioms Dominates.refl
#print axioms Dominates.trans
#print axioms exists_minimal
#print axioms dominates_image
#print axioms IsMinimal.contacts_preserved
#print axioms isMinimal_image
end W57.Active
