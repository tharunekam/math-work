import Fin10Support3kmy

namespace E128SupportExpected3kmy

open scoped BigOperators

def originalTenRel (x y : Fin 10) : Prop :=
  ((#[896, 832, 672, 592, 392, 324, 170, 85, 51, 15] : Array ℕ)[x.val]!).testBit y.val = true

instance (x y : Fin 10) : Decidable (originalTenRel x y) :=
  inferInstanceAs (Decidable
    (((#[896, 832, 672, 592, 392, 324, 170, 85, 51, 15] : Array ℕ)[x.val]!).testBit y.val = true))

theorem graph_exact_type : W160TenMeaning.rel = originalTenRel := rfl

theorem ten_vertex_exact_type (w : Fin 10 → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : (∑ x, w x) = 1)
    (hi : ∀ s : Fin 10 → Bool,
      (∀ i j, s i = true → s j = true → ¬originalTenRel i j) →
      (∑ x, if s x then w x else 0) ≤ 2/5) :
    ∃ t : Fin 10 → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧
      (∑ x, t x) = 1/2 ∧
      (∑ x, ∑ y, if originalTenRel x y then t x * t y else 0) ≤ 1/25 := by
  exact W160OriginalEvidence.ten_class_sparse_half w hw hm hi

theorem supported_sixteen_exact_type (k : Fin 59) (w : (Fin 8 ⊕ Fin 8) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset (Fin 8 ⊕ Fin 8),
      (∀ x ∈ I, ∀ y ∈ I, ¬W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (support : ∀ i, 0 < w i → W160TenTables.active k i = true) :
    ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 :=
  E128Session3kmy.mask_of_ten_class_support k w hw hn hind support

end E128SupportExpected3kmy
