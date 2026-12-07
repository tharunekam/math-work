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

namespace MathFleet.W853

private theorem sum_embeddings {k n : ℕ} (w : (Fin k → Fin n) → ℝ) :
    (∑ e : Fin k ↪ Fin n, w e) =
      ∑ f : Fin k → Fin n, if Function.Injective f then w f else 0 := by
  classical
  let e : (Fin k ↪ Fin n) ≃ {f : Fin k → Fin n // Function.Injective f} :=
    { toFun := fun x => ⟨x, x.injective⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl }
  calc
    _ = ∑ x : {f : Fin k → Fin n // Function.Injective f}, w x.1 := by
      apply Fintype.sum_equiv e
      intro x
      rfl
    _ = ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f), w f := by
      symm
      apply Finset.sum_subtype
      intro f
      simp
    _ = _ := by rw [Finset.sum_filter]

/-- A weighted sum over pairs of injections is a signed sum over two independent
domain permutations and unrestricted pairs of maps fixed by those permutations. -/
theorem signed_injection_weight {k n : ℕ}
    (w : (Fin k → Fin n) → (Fin k → Fin n) → ℝ) :
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, w e h) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
        if f ∘ σ = f ∧ g ∘ τ = g then
          (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) * w f g
        else 0 := by
  classical
  let T (f g : Fin k → Fin n) (σ τ : Equiv.Perm (Fin k)) : ℝ :=
    if f ∘ σ = f ∧ g ∘ τ = g then
      (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) * w f g
    else 0
  have point (f g : Fin k → Fin n) :
      (if Function.Injective f ∧ Function.Injective g then w f g else 0) =
        ∑ σ, ∑ τ, T f g σ τ := by
    calc
      _ = ((if Function.Injective f then (1 : ℤ) else 0) *
           (if Function.Injective g then (1 : ℤ) else 0)) • w f g := by
        by_cases hf : Function.Injective f <;> by_cases hg : Function.Injective g <;>
          simp [hf, hg]
      _ = _ := by
        rw [← stabilizer_sign_sum f, ← stabilizer_sign_sum g]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hf : f ∘ σ = f <;> by_cases hg : g ∘ τ = g <;>
          simp [T, hf, hg, zsmul_eq_mul]
  calc
    _ = ∑ e : Fin k ↪ Fin n, ∑ g : Fin k → Fin n,
          if Function.Injective g then w e g else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact sum_embeddings (fun g => w e g)
    _ = ∑ f : Fin k → Fin n, (if Function.Injective f then
          ∑ g : Fin k → Fin n, (if Function.Injective g then w f g else 0) else 0) :=
      sum_embeddings _
    _ = ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
          if Function.Injective f ∧ Function.Injective g then w f g else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : Function.Injective f <;> simp [hf]
    _ = ∑ f, ∑ g, ∑ σ, ∑ τ, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro g _
      exact point f g
    _ = ∑ f, ∑ σ, ∑ g, ∑ τ, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm
    _ = ∑ σ, ∑ f, ∑ g, ∑ τ, T f g σ τ := Finset.sum_comm
    _ = ∑ σ, ∑ f, ∑ τ, ∑ g, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm
    _ = ∑ σ, ∑ τ, ∑ f, ∑ g, T f g σ τ := by
      apply Finset.sum_congr rfl
      intro σ _
      exact Finset.sum_comm

/-- The matrix-product specialization used in the signed graph expansion. -/
theorem signed_injection_expansion {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ e : Fin k ↪ Fin n, ∑ h : Fin k ↪ Fin n, ∏ i : Fin k, B (e i) (h i)) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ∑ f : Fin k → Fin n, ∑ g : Fin k → Fin n,
        if f ∘ σ = f ∧ g ∘ τ = g then
          (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℝ) *
            ∏ i : Fin k, B (f i) (g i)
        else 0 :=
  signed_injection_weight (fun f g : Fin k → Fin n => ∏ i : Fin k, B (f i) (g i))

end MathFleet.W853
