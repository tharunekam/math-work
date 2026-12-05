import FormalConjecturesUtil

/-! # Translation uniqueness and Minkowski sums inside a Sidon set -/

namespace W69Rectangle

open scoped Pointwise

/-- Two translates of distinct elements cannot form a rectangle in a Sidon set.
The finite positive-difference API applies to the four endpoints alone. -/
private theorem collision {A : Set ℕ} (hA : IsSidon A) {x y t u : ℕ}
    (htu : t < u) (hxt : x + t ∈ A) (hxu : x + u ∈ A)
    (hyt : y + t ∈ A) (hyu : y + u ∈ A) : x = y := by
  let F : Finset ℕ := {x+t, x+u, y+t, y+u}
  have hsub : (F : Set ℕ) ⊆ A := by
    intro z hz
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hF : IsSidon (F : Set ℕ) := Set.IsSidon.subset hA hsub
  have e := Finset.IsSidon.eq_of_tsub hF
    (a₁ := x + u) (b₁ := x + t) (a₂ := y + u) (b₂ := y + t)
    (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
    (by omega) (by omega) (by omega)
  exact Nat.add_right_cancel e.1

/-- A set containing two distinct elements has at most one translation into
a fixed Sidon set. No finiteness assumption is needed. -/
theorem unique_translation {A S : Set ℕ} (hA : IsSidon A)
    (hS : ¬ S.Subsingleton) {t u : ℕ}
    (ht : (fun x : ℕ => x + t) '' S ⊆ A)
    (hu : (fun x : ℕ => x + u) '' S ⊆ A) : t = u := by
  by_contra hne
  apply hS
  intro x hx y hy
  have hxt := ht (Set.mem_image_of_mem _ hx)
  have hyt := ht (Set.mem_image_of_mem _ hy)
  have hxu := hu (Set.mem_image_of_mem _ hx)
  have hyu := hu (Set.mem_image_of_mem _ hy)
  rcases lt_or_gt_of_ne hne with h | h
  · exact collision hA h hxt hxu hyt hyu
  · exact collision hA h hxu hxt hyu hyt

/-- If all sums of two sets lie in a Sidon set, one factor has at most one element. -/
theorem minkowski_factor_subsingleton {A S T : Set ℕ} (hA : IsSidon A)
    (hadd : S + T ⊆ A) : S.Subsingleton ∨ T.Subsingleton := by
  by_cases hS : S.Subsingleton
  · exact Or.inl hS
  · right
    intro t ht u hu
    apply unique_translation hA hS
    · rintro z ⟨x, hx, rfl⟩
      exact hadd (Set.add_mem_add hx ht)
    · rintro z ⟨x, hx, rfl⟩
      exact hadd (Set.add_mem_add hx hu)

/-- A positive place-value weight on the first input preserves the same obstruction. -/
theorem weighted_factor_subsingleton {A S T : Set ℕ} (hA : IsSidon A)
    {w : ℕ} (hw : 0 < w)
    (hadd : ((fun x : ℕ => w*x) '' S) + T ⊆ A) :
    S.Subsingleton ∨ T.Subsingleton := by
  rcases minkowski_factor_subsingleton hA hadd with h | h
  · left
    intro x hx y hy
    have he : w * x = w * y := h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact ((Nat.mul_lt_mul_of_pos_left hxy hw).ne he).elim
    · exact hxy
    · exact ((Nat.mul_lt_mul_of_pos_left hyx hw).ne he.symm).elim
  · exact Or.inr h

end W69Rectangle
