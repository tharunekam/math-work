import Mathlib

namespace W163.StarDefect

private theorem binary (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> decide

theorem proportional_at_one {ι : Type*} (x y : ι → ZMod 2) (i : ι)
    (hi : x i = 1) (h : ∀ j, x i * y j = y i * x j) :
    y = (fun _ => 0) ∨ y = x := by
  rcases binary (y i) with h0 | h1
  · left
    funext j
    simpa [hi, h0] using h j
  · right
    funext j
    simpa [hi, h1] using h j

theorem cross_zero_iff {ι : Type*} (x y : ι → ZMod 2) :
    (∀ i j, x i * y j = y i * x j) ↔
      x = (fun _ => 0) ∨ y = (fun _ => 0) ∨ x = y := by
  classical
  constructor
  · intro h
    by_cases hx : x = (fun _ => 0)
    · exact Or.inl hx
    · have hi : ∃ i, x i = 1 := by
        by_contra hn
        apply hx
        funext j
        rcases binary (x j) with h0 | h1
        · exact h0
        · exact False.elim (hn ⟨j, h1⟩)
      obtain ⟨i, hi⟩ := hi
      rcases proportional_at_one x y i hi (h i) with hy | hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy.symm)
  · rintro (rfl | rfl | h)
    · simp
    · simp
    · subst y
      simp

theorem central_nonzero_unique {ι : Type*} (x y : ι → ZMod 2)
    (hx : x ≠ (fun _ => 0)) (hy : y ≠ (fun _ => 0))
    (h : ∀ i j, x i * y j = y i * x j) : x = y := by
  rcases (cross_zero_iff x y).mp h with h0 | h0 | h1
  · exact False.elim (hx h0)
  · exact False.elim (hy h0)
  · exact h1

theorem even_factor_injective (a b c d : ZMod 2)
    (h1 : b = d) (h2 : a+b = c+d) : a=c ∧ b=d := by
  subst d
  exact ⟨add_right_cancel h2, rfl⟩

theorem rank_factor (s a b : ZMod 2) (hs : s=1) :
    s*a+b = a+b := by rw [hs, one_mul]

#print axioms proportional_at_one
#print axioms cross_zero_iff
#print axioms central_nonzero_unique
#print axioms even_factor_injective
#print axioms rank_factor

end W163.StarDefect
