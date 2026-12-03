import Circuits

namespace W01Tensor

/-- Rational matroid interpretation of the row equations for a putative circuit dependence. -/
private theorem fibre_rat_rank_one (i j : Fin 4) (x y : Fin 4 → ℚ)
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


abbrev QBox := Matrix (Fin 4) (Fin 4) ℚ

/-- The extension of the full integer tensor array A to rational column coefficients. -/
def rationalA (x : QBox × QBox) : QBox :=
  P.map (Int.castRingHom ℚ) * x.1 + x.2 * (Q.map (Int.castRingHom ℚ)).transpose

/-- Each of the sixteen displayed circuits spans all rational dependencies supported on it,
    in the full 32-column array (two 4-by-4 coefficient grids). -/
theorem rational_full_support (i j : Fin 4) (u v : QBox) (h : rationalA (u,v) = 0)
    (hr : ∀ a b, (C (delta (i,j))).1 a b = 0 → u a b = 0)
    (hb : ∀ a b, (C (delta (i,j))).2 a b = 0 → v a b = 0) :
    ∃ n : ℚ,
      (∀ a b, u a b = n * ((C (delta (i,j))).1 a b : ℚ)) ∧
      (∀ a b, v a b = n * ((C (delta (i,j))).2 a b : ℚ)) := by
  have offR (a b : Fin 4) (ha : a ≠ i) : u a b = 0 :=
    hr a b (by simp [circuit_coordinates, onlyRow, ha])
  have offB (a b : Fin 4) (hb' : b ≠ j) : v a b = 0 :=
    hb a b (by simp [circuit_coordinates, onlyCol, hb'])
  have eqn (a b : Fin 4) : (P a i : ℚ) * u i b + v a j * (Q b j : ℚ) = 0 := by
    have full := congrFun (congrFun h a) b
    change (∑ k : Fin 4, (P a k : ℚ) * u k b) + (∑ k : Fin 4, v a k * (Q b k : ℚ)) = 0 at full
    have eR : (∑ k : Fin 4, (P a k : ℚ) * u k b) = (P a i : ℚ) * u i b := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro k _ hk
      simp [offR k b hk]
    have eB : (∑ k : Fin 4, v a k * (Q b k : ℚ)) = v a j * (Q b j : ℚ) := by
      apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      intro k _ hk
      simp [offB a k hk]
    rwa [eR, eB] at full
  obtain ⟨n, hx, hy⟩ := fibre_rat_rank_one i j (u i) (fun a => v a j) eqn
  refine ⟨n, ?_, ?_⟩
  · intro a b
    by_cases ha : a = i
    · subst a
      simpa [circuit_coordinates, onlyRow] using hx b
    · simp [circuit_coordinates, onlyRow, ha, offR a b ha]
  · intro a b
    by_cases ha : b = j
    · subst b
      simpa [circuit_coordinates, onlyCol] using hy a
    · simp [circuit_coordinates, onlyCol, ha, offB a b ha]

#print axioms rational_full_support
end W01Tensor
