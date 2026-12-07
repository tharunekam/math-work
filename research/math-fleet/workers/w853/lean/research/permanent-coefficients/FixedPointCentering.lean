import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MathFleet.W853

/-- An edge index fixed by the permutation can be summed independently of the
remaining indices. A zero sum in that coordinate kills the entire product. -/
theorem fixed_slot_sum_zero {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (a : Fin k) (ha : σ a = a) (w : Fin k → Fin n → ℝ)
    (hz : (∑ u, w a u) = 0) :
    (∑ f : Fin k → Fin n, if f ∘ σ = f then ∏ i, w i (f i) else 0) = 0 := by
  classical
  let move (i : {j : Fin k // j ≠ a}) : {j : Fin k // j ≠ a} :=
    ⟨σ i.1, fun h => i.2 (σ.injective (h.trans ha.symm))⟩
  let rest (h : {j : Fin k // j ≠ a} → Fin n) : ℝ :=
    if ∀ i, h (move i) = h i then ∏ i, w i.1 (h i) else 0
  have hfix (f : Fin k → Fin n) :
      f ∘ σ = f ↔ ∀ i : {j : Fin k // j ≠ a}, f (move i).1 = f i.1 := by
    constructor
    · intro h i
      exact congrFun h i.1
    · intro h
      funext i
      by_cases hi : i = a
      · subst i
        change f (σ a) = f a
        rw [ha]
      · exact h ⟨i, hi⟩
  calc
    _ = ∑ z : Fin n × ({j : Fin k // j ≠ a} → Fin n), w a z.1 * rest z.2 := by
      apply Fintype.sum_equiv (Equiv.funSplitAt a (Fin n))
      intro f
      change (if f ∘ σ = f then ∏ i, w i (f i) else 0) =
        w a (f a) * rest (fun i => f i.1)
      by_cases hf : f ∘ σ = f
      · have hr : rest (fun i => f i.1) =
              ∏ i : {j : Fin k // j ≠ a}, w i.1 (f i.1) :=
          if_pos ((hfix f).mp hf)
        rw [if_pos hf, hr]
        exact Fintype.prod_eq_mul_prod_subtype_ne (fun i => w i (f i)) a
      · have hr : rest (fun i => f i.1) = 0 :=
          if_neg (fun h => hf ((hfix f).mpr h))
        rw [if_neg hf, hr, mul_zero]
    _ = ∑ u : Fin n, ∑ h : {j : Fin k // j ≠ a} → Fin n, w a u * rest h :=
      Fintype.sum_prod_type _
    _ = ∑ h : {j : Fin k // j ≠ a} → Fin n, ∑ u : Fin n, w a u * rest h :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro h _
      rw [← Finset.sum_mul, hz, zero_mul]

/-- A fixed point on either side of a centered matrix contraction forces it to
vanish. The two centering hypotheses are stated as actual row and column sums. -/
theorem centered_fixed_point_contraction {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (row : ∀ x, (∑ y, B x y) = 0) (col : ∀ y, (∑ x, B x y) = 0)
    (σ τ : Equiv.Perm (Fin k))
    (hfix : (∃ a, σ a = a) ∨ (∃ a, τ a = a)) :
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) = 0 := by
  classical
  rcases hfix with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro g _
    by_cases hg : g ∘ τ = g
    · simpa [hg] using
        (fixed_slot_sum_zero σ a ha (fun i u => B u (g i)) (col (g a)))
    · simp [hg]
  · apply Finset.sum_eq_zero
    intro f _
    by_cases hf : f ∘ σ = f
    · simpa [hf] using
        (fixed_slot_sum_zero τ a ha (fun i v => B (f i) v) (row (f a)))
    · simp [hf]

end MathFleet.W853
