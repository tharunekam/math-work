import OMAStatements.S_oeis_a085807
import Mathlib

open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MathFleet.W853

/-- The total integer sign of the permutations fixing a map is its injectivity
indicator.  A swap inside any nonsingleton fiber reverses the sign. -/
theorem stabilizer_sign_sum {k n : ℕ} (f : Fin k → Fin n) :
    (∑ σ : Equiv.Perm (Fin k),
      if f ∘ σ = f then (Equiv.Perm.sign σ : ℤ) else 0) =
      if Function.Injective f then 1 else 0 := by
  classical
  by_cases hi : Function.Injective f
  · have hiff (σ : Equiv.Perm (Fin k)) : f ∘ σ = f ↔ σ = 1 := by
      constructor
      · intro hs
        apply Equiv.ext
        intro i
        exact hi (congrFun hs i)
      · rintro rfl
        rfl
    simp [hiff, hi]
  · have hex : ∃ a b : Fin k, f a = f b ∧ a ≠ b := by
      by_contra hn
      apply hi
      intro a b heq
      by_contra hab
      exact hn ⟨a, b, heq, hab⟩
    obtain ⟨a, b, heq, hab⟩ := hex
    have hswap (i : Fin k) : f (Equiv.swap a b i) = f i := by
      by_cases ha : i = a
      · subst i
        simpa only [Equiv.swap_apply_left] using heq.symm
      by_cases hb : i = b
      · subst i
        simpa only [Equiv.swap_apply_right] using heq
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    let W (σ : Equiv.Perm (Fin k)) : ℤ :=
      if f ∘ σ = f then (Equiv.Perm.sign σ : ℤ) else 0
    have flip (σ : Equiv.Perm (Fin k)) : W (Equiv.swap a b * σ) = -W σ := by
      have hp : f ∘ (Equiv.swap a b * σ) = f ∘ σ := by
        funext i
        exact hswap (σ i)
      dsimp only [W]
      rw [hp]
      by_cases hf : f ∘ σ = f <;> simp [hf, Equiv.Perm.sign_swap hab]
    have hs : (∑ σ, W σ) = ∑ σ, -W σ := by
      apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b))
      intro σ
      change W σ = -W (Equiv.swap a b * σ)
      rw [flip, neg_neg]
    rw [Finset.sum_neg_distrib] at hs
    rw [if_neg hi]
    change (∑ σ, W σ) = 0
    omega

end MathFleet.W853
