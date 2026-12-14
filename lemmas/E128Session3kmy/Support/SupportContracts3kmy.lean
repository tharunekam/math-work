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

/-- The original sixteen-vertex relation, stated independently of its imported name. -/
def originalVegaRel : (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel originalVegaRel := by
  intro x y
  cases x <;> cases y <;> unfold originalVegaRel <;> infer_instance

theorem vega_graph_exact_type : W160VegaRounding.adj = originalVegaRel := rfl

theorem choose_exact_type (w : (Fin 8 ⊕ Fin 8) → ℝ)
    (I : Finset (Fin 8 ⊕ Fin 8)) (j z : Fin 8 ⊕ Fin 8) :
    W160VegaRounding.choose w I j z =
      if z ∈ I then w z else if z = j then 1/2 - (∑ x ∈ I, w x) else 0 := rfl

theorem ordered_energy_exact_type (s : (Fin 8 ⊕ Fin 8) → ℝ) :
    W160VegaRounding.energy s =
      ∑ x : Fin 8 ⊕ Fin 8, ∑ y : Fin 8 ⊕ Fin 8,
        if originalVegaRel x y then s x * s y else 0 := rfl

/-- Literal graph and mask-energy endpoint.  The selected support premise remains. -/
theorem supported_sixteen_literal_type (k : Fin 59) (w : (Fin 8 ⊕ Fin 8) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset (Fin 8 ⊕ Fin 8),
      (∀ x ∈ I, ∀ y ∈ I, ¬originalVegaRel x y) →
      (∑ x ∈ I, w x) < 2/5)
    (support : ∀ i, 0 < w i → W160TenTables.active k i = true) :
    ∃ (I : Finset (Fin 8 ⊕ Fin 8)) (j : Fin 8 ⊕ Fin 8),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * (∑ x : Fin 8 ⊕ Fin 8, ∑ y : Fin 8 ⊕ Fin 8,
        if originalVegaRel x y then
          (if x ∈ I then w x else if x = j then 1/2 - (∑ i ∈ I, w i) else 0) *
          (if y ∈ I then w y else if y = j then 1/2 - (∑ i ∈ I, w i) else 0)
        else 0) ≤ 1 := by
  exact E128Session3kmy.mask_of_ten_class_support k w hw hn hind support

end E128SupportExpected3kmy
