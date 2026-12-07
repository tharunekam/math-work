import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MathFleet.W853

private theorem invariant_pow {k n : ℕ} {σ : Equiv.Perm (Fin k)}
    (f : Fin k → Fin n) (hf : f ∘ σ = f) (m : ℕ) :
    ∀ i, f ((σ ^ m) i) = f i := by
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [pow_succ]
    exact (ih (σ i)).trans (congrFun hf i)

/-- Giving labels to the cycles of a permutation is equivalent to giving
labels to its indices with the condition that the permutation preserves them. -/
private noncomputable def cycleLabelEquiv {k n : ℕ} (σ : Equiv.Perm (Fin k)) :
    {f : Fin k → Fin n // f ∘ σ = f} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) where
  toFun f := Quotient.lift f.1 (by
    intro i j hij
    obtain ⟨m, hm⟩ := (show σ.SameCycle i j from hij).exists_nat_pow_eq
    rw [← hm]
    exact (invariant_pow f.1 f.2 m i).symm)
  invFun h := ⟨fun i => h (Quotient.mk _ i), by
    funext i
    apply congrArg h
    apply Quotient.sound
    exact (Equiv.Perm.SameCycle.refl σ i).apply_left⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv h := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)

/-- Sum over actual cycle labels, including labels shared by different cycles. -/
theorem fixed_label_sum_cycle {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (w : (Fin k → Fin n) → ℝ) :
    (∑ f : Fin k → Fin n, if f ∘ σ = f then w f else 0) =
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
        w (fun i => a (Quotient.mk _ i)) := by
  classical
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => f ∘ σ = f), w f := by
      rw [Finset.sum_filter]
    _ = ∑ f : {f : Fin k → Fin n // f ∘ σ = f}, w f.1 := by
      apply Finset.sum_subtype
      intro f
      simp
    _ = _ := by
      apply Fintype.sum_equiv (cycleLabelEquiv σ)
      intro f
      rfl

/-- Each index is an edge between its two cycles. The contraction is the sum
of the edge product over all independent assignments to these two vertex sets. -/
theorem cycle_incidence_contraction {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin k)) :
    (∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
      if f ∘ σ = f ∧ g ∘ τ = g then ∏ i : Fin k, B (f i) (g i) else 0) =
      ∑ a : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n,
      ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        ∏ i : Fin k, B (a (Quotient.mk _ i)) (b (Quotient.mk _ i)) := by
  classical
  let W (f g : Fin k → Fin n) := ∏ i, B (f i) (g i)
  calc
    _ = ∑ f : Fin k → Fin n, (if f ∘ σ = f then
          ∑ g : Fin k → Fin n, (if g ∘ τ = g then W f g else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f ∘ σ = f <;> simp [hf, W]
    _ = ∑ f : Fin k → Fin n, (if f ∘ σ = f then
          ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
            W f (fun i => b (Quotient.mk _ i)) else 0) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [fixed_label_sum_cycle τ (W f)]
    _ = _ := fixed_label_sum_cycle σ
      (fun f => ∑ b : Quotient (Equiv.Perm.SameCycle.setoid τ) → Fin n,
        W f (fun i => b (Quotient.mk _ i)))

end MathFleet.W853
