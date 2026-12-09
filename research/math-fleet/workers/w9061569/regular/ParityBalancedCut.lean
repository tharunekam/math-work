import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The off-diagonal contribution to an integer symmetric principal block
is even. This is the matrix handshaking mechanism used in the parity cut. -/
theorem symmetric_zero_diagonal_block_even {n : ℕ}
    (M : Fin n → Fin n → ℤ) (S : Finset (Fin n))
    (hsym : ∀ i j, M i j = M j i) (hdiag : ∀ i, M i i = 0) :
    ∃ e : ℤ, (∑ i ∈ S, ∑ j ∈ S, M i j) = 2 * e := by
  classical
  let low (i j : Fin n) := if i < j then M i j else 0
  have hsplit (i j : Fin n) : M i j = low i j + low j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [low, h, not_lt_of_ge h.le]
    · subst j
      simp [low, hdiag]
    · simp [low, h, not_lt_of_ge h.le, hsym i j]
  refine ⟨∑ i ∈ S, ∑ j ∈ S, low i j, ?_⟩
  have hswap : (∑ i ∈ S, ∑ j ∈ S, low j i) =
      ∑ i ∈ S, ∑ j ∈ S, low i j := by
    rw [Finset.sum_comm]
  calc
    (∑ i ∈ S, ∑ j ∈ S, M i j) =
        ∑ i ∈ S, ∑ j ∈ S, (low i j + low j i) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i ∈ S, ∑ j ∈ S, low i j) + (∑ i ∈ S, ∑ j ∈ S, low j i) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i ∈ S, ∑ j ∈ S, low i j) := by rw [hswap]; ring

private theorem int_le_square (z : ℤ) : z ≤ z^2 := by
  by_cases h : 1 ≤ z
  · have hp := mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z-1 by omega)
    nlinarith only [hp]
  · have hp := mul_nonneg_of_nonpos_of_nonpos (show z ≤ 0 by omega)
        (show z-1 ≤ 0 by omega)
    nlinarith only [hp]

/-- Integer deviations of total zero with an odd partial sum cost at least
 two units of squared norm. The two finite sums represent a cut's sides. -/
theorem parity_corrected_cut_deviation {V : Type*} (S T : Finset V)
    (z : V → ℤ) (a : ℤ)
    (hzero : (∑ i ∈ S, z i) + (∑ i ∈ T, z i) = 0)
    (hodd : (∑ i ∈ S, z i) = 2*a+1) :
    2 ≤ (∑ i ∈ S, (z i)^2) + (∑ i ∈ T, (z i)^2) := by
  classical
  have hs : (∑ i ∈ S, z i) ≤ ∑ i ∈ S, (z i)^2 :=
    Finset.sum_le_sum fun i _ => int_le_square (z i)
  have ht : (∑ i ∈ T, z i) ≤ ∑ i ∈ T, (z i)^2 :=
    Finset.sum_le_sum fun i _ => int_le_square (z i)
  have hsn : (∑ i ∈ S, -z i) ≤ ∑ i ∈ S, (z i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [neg_sq] using int_le_square (-z i)
  have htn : (∑ i ∈ T, -z i) ≤ ∑ i ∈ T, (z i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [neg_sq] using int_le_square (-z i)
  rw [Finset.sum_neg_distrib] at hsn htn
  omega

/-- Scalar form of the extra two-unit correction to the ordinary rounded
cut inequality. -/
theorem parity_corrected_regular_cut (N D s b a energy : ℤ)
    (hN : 0 < N) (hmean : D*s = N*a)
    (henergy : energy = s*(s+D^2-N)+b)
    (hgap : N*a^2+2 ≤ energy) :
    (N-D^2)*s*(N-s)+2*N ≤ N*b := by
  have hprod := mul_le_mul_of_nonneg_left hgap hN.le
  have hsq : (D*s)^2 = (N*a)^2 := by rw [hmean]
  nlinarith only [hprod, hsq, congrArg (fun x : ℤ => N*x) henergy]

end Erdos552

#print axioms Erdos552.symmetric_zero_diagonal_block_even
#print axioms Erdos552.parity_corrected_cut_deviation
#print axioms Erdos552.parity_corrected_regular_cut
