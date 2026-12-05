import CofinalBalance

/-! The parity tangent to the signed degree moment, in canonical face counts.
The two face counts use eight rooted flags for each geometric square. -/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.EmptySquare

private theorem vertex_parity_tangent (n r d : ℕ) (hr : (n+r)%2 = 1) :
    2*(r : ℤ)*(2*(d : ℤ)-(n : ℤ)) ≤
      (2*(d : ℤ)-(n : ℤ))^2 + ((r : ℤ)^2-1) := by
  have hne : 2*(d : ℤ)-(n : ℤ)-(r : ℤ) ≠ 0 := by omega
  have hpos := sq_pos_of_ne_zero hne
  have hone : (1 : ℤ) ≤ (2*(d : ℤ)-(n : ℤ)-(r : ℤ))^2 := by omega
  nlinarith only [hone]

/-- Finite-dimensional vacancy price tangent. When n and r have opposite
parity, the signed degree differs from r by at least one at every vertex. -/
theorem parity_vacancy_tangent {n r : ℕ} (hr : (n+r)%2 = 1)
    (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    2*(r : ℤ)*(4*(H.edgeSet.ncard : ℤ)-(n : ℤ)*2^n) ≤
      (2 : ℤ)^n*((n : ℤ)+(r : ℤ)^2-1) + (emptyCount H : ℤ) - (oppositeCount H : ℤ) := by
  classical
  have ord : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_pi]
  have shake : (∑ v : Fin n → Bool, (H.degree v : ℤ)) = 2*(H.edgeSet.ncard : ℤ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard H
  have first : (∑ v : Fin n → Bool, (2*(H.degree v : ℤ)-(n : ℤ))) =
      4*(H.edgeSet.ncard : ℤ)-(n : ℤ)*2^n := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, shake, Finset.sum_const, Finset.card_univ, ord]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin n → Bool)))
    (fun v _ => vertex_parity_tangent n r (H.degree v) hr)
  rw [← Finset.mul_sum, first, Finset.sum_add_distrib, signed_degree_moment H hH hfree,
      Finset.sum_const, Finset.card_univ, ord] at hs
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  linarith only [hs]

#print axioms parity_vacancy_tangent
end MathFleet.W58.EmptySquare
