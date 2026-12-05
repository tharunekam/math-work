import EmptySquare

/-! The integer secant for the factorial degree moment sharpens the finite
covered-square bound. Counts use the rooted, ordered convention of the
upstream identity, with eight flags per geometric square. -/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.EmptySquare

private theorem degree_secant (d : ℕ) (t : ℤ) :
    2 * t * (d : ℤ) - t * (t+1) ≤ ((d * (d-1) : ℕ) : ℤ) := by
  have hn : 0 ≤ ((d : ℤ)-t) * ((d : ℤ)-t-1) := by
    by_cases hl : (d : ℤ) ≤ t
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  cases d with
  | zero => simp at hn ⊢; nlinarith only [hn]
  | succ d =>
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ] at hn ⊢
    nlinarith only [hn]

/-- A family of linear inequalities indexed by an integer degree. -/
theorem integer_empty_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) (t : ℤ) :
    (2 : ℤ)^n * ((n : ℤ) * ((n : ℤ)-1) - 4*t*(t+1)) +
      (16*t - 8*((n : ℤ)-1)) * (H.edgeSet.ncard : ℤ) ≤
      (emptyCount H : ℤ) - (oppositeCount H : ℤ) := by
  have id := (OMA.R_Erdos86_erdos_86_R2.square_sum_identities H hH hfree).2
  change (emptyCount H : ℤ) - (oppositeCount H : ℤ) =
    (n : ℤ) * ((n : ℤ)-1) * 2^n - 8*((n : ℤ)-1)*(H.edgeSet.ncard : ℤ) +
    4 * ∑ v : Fin n → Bool, ((H.degree v * (H.degree v - 1) : ℕ) : ℤ) at id
  have hand : (∑ v : Fin n → Bool, (H.degree v : ℤ)) = 2 * (H.edgeSet.ncard : ℤ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard H
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
    (fun v _ => degree_secant (H.degree v) t)
  have order : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_pi]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, order, Nat.cast_pow, Nat.cast_ofNat, hand] at sum
  nlinarith only [id, sum]

/-- Every square-free 683-edge eight-cube has at least one empty geometric
square, in addition to the number of opposite-only two-edge squares. -/
theorem eight_cube_vacancy (H : SimpleGraph (Fin 8 → Bool))
    (hH : H ≤ hypercube 8) (hfree : ¬ cycleGraph 4 ⊑ H)
    (he : 683 ≤ H.edgeSet.ncard) :
    oppositeCount H + 8 ≤ emptyCount H := by
  have h := integer_empty_bound H hH hfree 5
  rw [show (2 : ℤ)^8 * (8*(8-1) - 4*5*(5+1)) = -16384 by decide,
      show (16 : ℤ)*5 - 8*(8-1) = 24 by decide] at h
  omega

theorem eight_cube_covered_upper (H : SimpleGraph (Fin 8 → Bool))
    (hH : H ≤ hypercube 8) (hfree : ¬ cycleGraph 4 ⊑ H)
    (hc : emptyCount H = 0) : H.edgeSet.ncard ≤ 682 := by
  by_contra! he
  have h := eight_cube_vacancy H hH hfree (by omega)
  omega

#print axioms integer_empty_bound
#print axioms eight_cube_vacancy
#print axioms eight_cube_covered_upper

end MathFleet.W58.EmptySquare
