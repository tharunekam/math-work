import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Asymmetric

open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- Completing the square preserves the signed-degree error at every vertex. -/
theorem signed_square_identity (d : ℤ) (x : V → ℤ) :
    3 * (2 * d * (∑ i, x i) - 3 * ∑ i, (x i) ^ 2) + ∑ i, (3 * x i - d) ^ 2 =
      (Fintype.card V : ℤ) * d ^ 2 := by
  have h (i : V) : (3 * x i - d) ^ 2 = d ^ 2 - 6 * d * x i + 9 * (x i) ^ 2 := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Red and blue caps are weighted by the actual ordered-pair counts. -/
theorem weighted_cap_of_pair_counts (A B N T red blue X : ℤ)
    (hpairs : red + blue = N * (N - 1)) (hdiff : red - blue = X)
    (hcap : T ≤ (A - 1) * red + (B - 1) * blue) :
    2 * T ≤ (A + B - 2) * N * (N - 1) + (A - B) * X := by
  have expand : 2 * ((A - 1) * red + (B - 1) * blue) =
      (A + B - 2) * (red + blue) + (A - B) * (red - blue) := by ring
  rw [hpairs, hdiff] at expand
  nlinarith only [hcap, expand]

/-- Goodman's identity and the two oriented edge caps control both the order
and the squared deviations of all signed degrees from (A-B)/3. -/
theorem asymmetric_order_with_residual (A B N T : ℤ) (x : V → ℤ)
    (hcard : N = (Fintype.card V : ℤ))
    (hgood : 4 * T + 6 * N ^ 2 = N ^ 3 + 5 * N + 3 * ∑ i, (x i) ^ 2)
    (hcap : 2 * T ≤ (A + B - 2) * N * (N - 1) + (A - B) * ∑ i, x i) :
    3 * N * (N - 1) * (N - 1 - 2 * (A + B)) + ∑ i, (3 * x i - (A - B)) ^ 2 ≤
      N * (A - B) ^ 2 := by
  have hs := signed_square_identity (A - B) x
  rw [← hcard] at hs
  nlinarith only [hgood, hcap, hs]

/-- The off-diagonal order bound with all degree errors dropped. -/
theorem asymmetric_order (A B N T : ℤ) (x : V → ℤ) (hN : 0 < N)
    (hcard : N = (Fintype.card V : ℤ))
    (hgood : 4 * T + 6 * N ^ 2 = N ^ 3 + 5 * N + 3 * ∑ i, (x i) ^ 2)
    (hcap : 2 * T ≤ (A + B - 2) * N * (N - 1) + (A - B) * ∑ i, x i) :
    3 * (N - 1) * (N - 1 - 2 * (A + B)) ≤ (A - B) ^ 2 := by
  have h := asymmetric_order_with_residual A B N T x hcard hgood hcap
  have hs : 0 ≤ ∑ i, (3 * x i - (A - B)) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_contra! hbad
  have hp := mul_pos hN (sub_pos.mpr hbad)
  nlinarith only [h, hs, hp]

end Erdos77Asymmetric

#print axioms Erdos77Asymmetric.signed_square_identity
#print axioms Erdos77Asymmetric.weighted_cap_of_pair_counts
#print axioms Erdos77Asymmetric.asymmetric_order_with_residual
#print axioms Erdos77Asymmetric.asymmetric_order
