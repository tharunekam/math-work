import W251Sampling
import W251LocalEnergy

/-! # Expected correction for the six-vertex integer flag score -/

open scoped BigOperators

noncomputable section

namespace W251SlotProducts

open W251Sampling W251LocalEnergy

/-- Positions zero through three form the common labeled type. -/
def root4 {V : Type*} (s : Fin 6 → V) (i : Fin 4) : V := s (i.castAdd 2)

private def fourRootEquiv (V : Type*) : (Fin 6 → V) ≃ (Fin 4 → V) × V × V where
  toFun s := (root4 s, s 4, s 5)
  invFun p := ![p.1 0, p.1 1, p.1 2, p.1 3, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨r, a, b⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

private def edgePairEquiv (V : Type*) : (Fin 6 → V) ≃ V × (V × V) × (V × V) × V where
  toFun s := (s 0, (s 1, s 2), (s 3, s 4), s 5)
  invFun p := ![p.1, p.2.1.1, p.2.1.2, p.2.2.1.1, p.2.2.1.2, p.2.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨v, ⟨a,b⟩, ⟨c,d⟩, t⟩; rfl

private def tripleEquiv (V : Type*) : (Fin 3 → V) ≃ V × (V × V) where
  toFun s := (s 0, s 1, s 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨v, a, b⟩; rfl

theorem extensionAverage_eq_mean {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    extensionAverage k n w = mean w := by
  simp [extensionAverage, mean, Fintype.card_fun]

private theorem mean_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : mean (fun x => g (e x)) = mean g := by
  unfold mean
  rw [e.sum_comp g, Fintype.card_congr e]

private theorem mean_product {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    mean g = mean (fun a => mean (fun b => g (a,b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← Finset.sum_mul]
  ring

theorem mean_scale {α : Type*} [Fintype α] (c : ℝ) (w : α → ℝ) :
    mean (fun x => c * w x) = c * mean w := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

theorem mean_scale_right {α : Type*} [Fintype α] (w : α → ℝ) (c : ℝ) :
    mean (fun x => w x * c) = mean w * c := by
  unfold mean
  rw [← Finset.sum_mul]
  ring

theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp [ne_of_gt h]

theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_nonneg {α : Type*} [Fintype α] (g : α → ℝ) (h : ∀ x, 0 ≤ g x) :
    0 ≤ mean g :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

/-- A uniformly sampled six-tuple gives a uniformly sampled four-root and
two independent singleton extensions, in that order. -/
theorem four_root_average (n : ℕ) (g : (Fin 4 → Fin n) → Fin n → Fin n → ℝ) :
    extensionAverage 6 n (fun s => g (root4 s) (s 4) (s 5)) =
      mean (fun r : Fin 4 → Fin n => mean (fun a : Fin n => mean (g r a))) := by
  rw [extensionAverage_eq_mean]
  let w : (Fin 4 → Fin n) × Fin n × Fin n → ℝ := fun p => g p.1 p.2.1 p.2.2
  change mean (fun s => w (fourRootEquiv (Fin n) s)) = _
  rw [mean_reindex, mean_product w]
  apply congrArg mean
  funext r
  exact mean_product (fun p : Fin n × Fin n => g r p.1 p.2)

/-- A nonnegative root mask preserves positivity of every conditional pair
expectation. The root and its extensions may repeat vertices. -/
theorem masked_four_root_nonneg (n : ℕ) (mask : (Fin 4 → Fin n) → ℝ)
    (g : (Fin 4 → Fin n) → Fin n → Fin n → ℝ)
    (hm : ∀ r, 0 ≤ mask r)
    (hg : ∀ r, 0 ≤ mean (fun a : Fin n => mean (g r a))) :
    0 ≤ extensionAverage 6 n (fun s => mask (root4 s) * g (root4 s) (s 4) (s 5)) := by
  rw [four_root_average n (fun r a b => mask r * g r a b)]
  apply mean_nonneg
  intro r
  simp_rw [mean_scale]
  exact mul_nonneg (hm r) (hg r)

/-- Conditional edge density at the root, with its other two vertices ordered. -/
def rootedEdgeMean {V : Type*} [Fintype V] (e : V → V → V → ℝ) (v : V) : ℝ :=
  mean (fun p : V × V => e v p.1 p.2)

/-- Averaging conditional edge densities is sampling an ordered triple. -/
theorem rooted_edge_average (n : ℕ) (e : Fin n → Fin n → Fin n → ℝ) :
    mean (rootedEdgeMean e) = extensionAverage 3 n (fun s => e (s 0) (s 1) (s 2)) := by
  rw [extensionAverage_eq_mean]
  let g : Fin n × (Fin n × Fin n) → ℝ := fun p => e p.1 p.2.1 p.2.2
  change _ = mean (fun s => g (tripleEquiv (Fin n) s))
  rw [mean_reindex, mean_product g]
  <;> rfl

private theorem mean_two_pairs {V : Type*} [Fintype V] [Nonempty V]
    (a b : V × V → ℝ) :
    mean (fun p : (V × V) × (V × V) × V => a p.1 * b p.2.1) = mean a * mean b := by
  rw [mean_product (fun p : (V × V) × (V × V) × V => a p.1 * b p.2.1)]
  calc
    _ = mean (fun x : V × V => a x * mean b) := by
      apply congrArg mean
      funext x
      rw [mean_product (fun p : (V × V) × V => a x * b p.1)]
      simp_rw [mean_const]
      exact mean_scale (a x) b
    _ = _ := mean_scale_right _ _

/-- The one-root term uses positions 1,2 and 3,4 as independent ordered pairs.
Position 5 is unused. The host is nonempty so integrating it contributes one. -/
theorem one_root_edge_product (n : ℕ) (hn : 0 < n) (e : Fin n → Fin n → Fin n → ℝ) :
    extensionAverage 6 n (fun s =>
      (e (s 0) (s 1) (s 2) - 4 / 9) * (1 - e (s 0) (s 3) (s 4))) =
    mean (fun v => (rootedEdgeMean e v - 4 / 9) * (1 - rootedEdgeMean e v)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [extensionAverage_eq_mean]
  let g : Fin n × (Fin n × Fin n) × (Fin n × Fin n) × Fin n → ℝ := fun p =>
    (e p.1 p.2.1.1 p.2.1.2 - 4 / 9) * (1 - e p.1 p.2.2.1.1 p.2.2.1.2)
  change mean (fun s => g (edgePairEquiv (Fin n) s)) = _
  rw [mean_reindex, mean_product g]
  apply congrArg mean
  funext v
  let a : Fin n × Fin n → ℝ := fun p => e v p.1 p.2 - 4 / 9
  let b : Fin n × Fin n → ℝ := fun p => 1 - e v p.1 p.2
  change mean (fun p : (Fin n × Fin n) × (Fin n × Fin n) × Fin n => a p.1 * b p.2.1) = _
  rw [mean_two_pairs]
  simp only [a, b, mean_sub, mean_const, rootedEdgeMean]

end W251SlotProducts
