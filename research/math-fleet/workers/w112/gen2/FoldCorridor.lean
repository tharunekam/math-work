import OMAReductions.R_mo_364725_R2

/-! Endpoint cancellation for a path of literal physical chambers in the link
of a codimension-two simplex. A return path cancels two occurrences of the
same physical ridge in its original orientation. -/
namespace W112.FoldCorridor

open OMA.S_mo_364725
open OMA.R_mo_364725_R2 (sgn_self_insert sgn_insert_before sgn_insert_after sgn_square)

variable {m : ℕ}

abbrev Face (m : ℕ) := Finset (Fin m)

def ridgeSign (F : Face m) (x : Fin m) : ℤ := sgn (insert x F) x

def endpoint (F : Face m) (x y : Fin m) (c : ℤ) : ℤ :=
  sgn (insert y (insert x F)) y * c

theorem chamber_balance (F : Face m) (x y : Fin m) (c : ℤ) (hx : x ∉ F) (hy : y ∉ F)
    (neq : x ≠ y) :
    ridgeSign F x * endpoint F x y c + ridgeSign F y * endpoint F y x c = 0 := by
  rcases lt_trichotomy x y with h | he | h
  · simp only [ridgeSign,endpoint,sgn_self_insert,sgn_insert_before F hx h,
      sgn_insert_after F (not_lt.mpr h.le)]
    ring
  · exact False.elim (neq he)
  · simp only [ridgeSign,endpoint,sgn_self_insert,sgn_insert_before F hy h,
      sgn_insert_after F (not_lt.mpr h.le)]
    ring

/-- N+1 chambers may use arbitrary integer coefficients. Internal agreement
means exactly that the two contributions cancel on their common ridge. -/
theorem endpoint_transfer (F : Face m) (v : ℕ → Fin m) (c : ℕ → ℤ) (N : ℕ)
    (valid : ∀ i ≤ N, v i ∉ F ∧ v (i+1) ∉ F ∧ v i ≠ v (i+1))
    (agree : ∀ i < N, endpoint F (v (i+1)) (v i) (c i) +
      endpoint F (v (i+1)) (v (i+2)) (c (i+1)) = 0) :
    ridgeSign F (v 0) * endpoint F (v 0) (v 1) (c 0) +
      ridgeSign F (v (N+1)) * endpoint F (v (N+1)) (v N) (c N) = 0 := by
  have initialSegments : ∀ i ≤ N, ridgeSign F (v 0) * endpoint F (v 0) (v 1) (c 0) +
      ridgeSign F (v (i+1)) * endpoint F (v (i+1)) (v i) (c i) = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨hx,hy,neq⟩ := valid 0 hi
      exact chamber_balance F (v 0) (v 1) (c 0) hx hy neq
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      obtain ⟨hx,hy,neq⟩ := valid (i+1) hi
      have step := chamber_balance F (v (i+1)) (v (i+2)) (c (i+1)) hx hy neq
      have glue := agree i (by omega)
      linear_combination prev + step - ridgeSign F (v (i+1)) * glue
  exact initialSegments N (by omega)

/-- A fold returns to the same physical ridge. Its actual two endpoint
coefficients then have opposite values. -/
theorem fold_cancels (F : Face m) (v : ℕ → Fin m) (c : ℕ → ℤ) (N : ℕ)
    (valid : ∀ i ≤ N, v i ∉ F ∧ v (i+1) ∉ F ∧ v i ≠ v (i+1))
    (agree : ∀ i < N, endpoint F (v (i+1)) (v i) (c i) +
      endpoint F (v (i+1)) (v (i+2)) (c (i+1)) = 0)
    (returns : v (N+1) = v 0) :
    endpoint F (v 0) (v 1) (c 0) + endpoint F (v (N+1)) (v N) (c N) = 0 := by
  have h := endpoint_transfer F v c N valid agree
  rw [returns] at h ⊢
  rw [←mul_add] at h
  rcases mul_eq_zero.mp h with zero | result
  · have square := sgn_square (insert (v 0) F) (v 0)
    change sgn (insert (v 0) F) (v 0) = 0 at zero
    rw [zero] at square
    norm_num at square
  · exact result

end W112.FoldCorridor
