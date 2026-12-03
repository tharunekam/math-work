import Circuits

namespace W01Tensor

/-- Any integral dependence supported on a displayed column of C is an integral multiple of it. -/
theorem support_rank_one (i j : Fin 4) (z : Box × Box) (hz : A z = 0)
    (hr : ∀ a b, (C (delta (i,j))).1 a b = 0 → z.1 a b = 0)
    (hb : ∀ a b, (C (delta (i,j))).2 a b = 0 → z.2 a b = 0) :
    ∃ n : ℤ, z = n • C (delta (i,j)) := by
  let x := z.1 i
  let y := fun a => z.2 a j
  have zform : z = (onlyRow i x, onlyCol j y) := by
    apply Prod.ext
    · funext a b
      by_cases h : a = i
      · subst a; simp [onlyRow, x]
      · have hh := hr a b (by simp [circuit_coordinates, onlyRow, h])
        simp [onlyRow, h, hh]
    · funext a b
      by_cases h : b = j
      · subst b; simp [onlyCol, y]
      · have hh := hb a b (by simp [circuit_coordinates, onlyCol, h])
        simp [onlyCol, h, hh]
  obtain ⟨n, hx, hy⟩ := supported_dependence i j x y (zform ▸ hz)
  refine ⟨n, ?_⟩
  rw [zform, circuit_coordinates]
  apply Prod.ext
  · funext a b
    change (if a = i then x b else 0) = n * (if a = i then Q b j else 0)
    by_cases h : a = i <;> simp [h, hx]
  · funext a b
    change (if b = j then y a else 0) = n * (if b = j then -P a i else 0)
    by_cases h : b = j <;> simp [h, hy]


/-- Rational matroid interpretation of the row equations for a putative circuit dependence. -/
theorem rational_support_rank_one (i j : Fin 4) (x y : Fin 4 → ℚ)
    (h : ∀ a b : Fin 4, (P a i : ℚ) * x b + y a * (Q b j : ℚ) = 0) :
    ∃ n : ℚ, (∀ b, x b = n * (Q b j : ℚ)) ∧ (∀ a, y a = n * (-(P a i : ℚ))) := by
  have pfirst : ∀ i, P 0 i = 1 := by decide
  have qdiag : ∀ j, Q j j = 1 := by decide
  have hx (b : Fin 4) : x b = -y 0 * (Q b j : ℚ) := by
    have hh := h 0 b
    rw [pfirst, Int.cast_one, one_mul] at hh
    linarith only [hh]
  refine ⟨-y 0, hx, ?_⟩
  intro a
  have hh := h a j
  rw [hx j, qdiag, Int.cast_one, mul_one, mul_one] at hh
  nlinarith only [hh]

#print axioms rational_support_rank_one

#print axioms support_rank_one
end W01Tensor
