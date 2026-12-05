import Structural
import Mathlib.Tactic.FieldSimp

namespace Ramsey165.Structural

/-- If each rainbow triangle is hit, the deleted edges account for its mass.
The absolute load errors are charged across all available edges, so this
bound applies to every deletion set at once. -/
theorem rainbow_cover {T E : Type*} (triangles : Finset T) (edges deleted : Finset E)
    (load : T → E → ℚ) (base error : E → ℚ)
    (sub : deleted ⊆ edges) (nonnegative : ∀ e ∈ edges, 0 ≤ error e)
    (cover : ∀ t ∈ triangles, 1 ≤ ∑ e ∈ deleted, load t e)
    (control : ∀ e ∈ deleted, (∑ t ∈ triangles, load t e) ≤ base e + error e) :
    (triangles.card : ℚ) ≤ (∑ e ∈ deleted, base e) + ∑ e ∈ edges, error e := by
  have smaller : (∑ e ∈ deleted, error e) ≤ ∑ e ∈ edges, error e :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun e he _ => nonnegative e he)
  calc
    _ = ∑ _t ∈ triangles, (1:ℚ) := by simp
    _ ≤ ∑ t ∈ triangles, ∑ e ∈ deleted, load t e := Finset.sum_le_sum cover
    _ = ∑ e ∈ deleted, ∑ t ∈ triangles, load t e := Finset.sum_comm
    _ ≤ ∑ e ∈ deleted, (base e + error e) := Finset.sum_le_sum control
    _ = (∑ e ∈ deleted, base e) + ∑ e ∈ deleted, error e := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (le_refl _) smaller

/-- Normalize the fixed-projection covariance estimate for two independent
template layers. Whole-cell overlap and each marginal fibre mass are separate. -/
theorem relative_variance (n p q s₁ s₂ overlap : ℚ) (hn : 0 < n) (hp : 0 < p)
    (hq : 0 < q) :
    (n*overlap*p*q + n*s₁*p*q^2 + n*s₂*p^2*q)/(n*p*q)^2 =
    overlap/(n*p*q) + s₁/(n*p) + s₂/(n*q) := by
  field_simp

/-- The normalizer for expected incidences is common to all three colors. -/
theorem normalized_cover {F₁ F₂ F₃ E₁ E₂ E₃ μ₁ μ₂ μ₃ B T err : ℚ}
    (bpos : 0 < B) (e₁ : 0 < E₁) (e₂ : 0 < E₂) (e₃ : 0 < E₃)
    (common₁ : E₁*μ₁=B) (common₂ : E₂*μ₂=B) (common₃ : E₃*μ₃=B)
    (cover : T ≤ F₁*μ₁ + F₂*μ₂ + F₃*μ₃ + err) :
    (T-err)/B ≤ F₁/E₁ + F₂/E₂ + F₃/E₃ := by
  rw [div_le_iff₀ bpos]
  have term (F E μ : ℚ) (ep : 0 < E) (h : E*μ=B) : (F/E)*B = F*μ := by
    rw [← h]
    field_simp
  rw [add_mul, add_mul, term F₁ E₁ μ₁ e₁ common₁,
    term F₂ E₂ μ₂ e₂ common₂, term F₃ E₃ μ₃ e₃ common₃]
  linarith

end Ramsey165.Structural

#print axioms Ramsey165.Structural.rainbow_cover
#print axioms Ramsey165.Structural.relative_variance
#print axioms Ramsey165.Structural.normalized_cover
