import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite leave cuts in the Erdős 552(ii) graph problem. Here a and b count
neighbors of each vertex on the two sides. The cut counting identities are
derived by ordered common-neighbor counts in the accompanying graph proof.
-/
namespace Erdos552.LeaveCut

/-- The exact energy of a cut. The three supplied counts come from the two
internal ordered-pair counts and the cross-pair count of a C₄-free graph. -/
theorem energy {V : Type*} [Fintype V] (a b : V → ℤ) (p q hs ht boundary : ℤ)
    (hss : ∑ v, (a v) ^ 2 = p ^ 2 - hs + boundary)
    (htt : ∑ v, (b v) ^ 2 = q ^ 2 - ht + boundary)
    (hst : ∑ v, a v * b v = p * q - boundary) :
    (p + q) ^ 2 * boundary = q ^ 2 * hs + p ^ 2 * ht +
      ∑ v, (q * a v - p * b v) ^ 2 := by
  have e : (∑ v, (q * a v - p * b v) ^ 2) =
      q ^ 2 * (∑ v, (a v) ^ 2) + p ^ 2 * (∑ v, (b v) ^ 2)
        - (2 * p * q) * (∑ v, a v * b v) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [e, hss, htt, hst]
  ring

/-- Integral lower bound on the number of crossing leave edges. -/
theorem boundary_bound {V : Type*} [Fintype V] (a b : V → ℤ) (p q hs ht boundary : ℤ)
    (hss : ∑ v, (a v) ^ 2 = p ^ 2 - hs + boundary)
    (htt : ∑ v, (b v) ^ 2 = q ^ 2 - ht + boundary)
    (hst : ∑ v, a v * b v = p * q - boundary) :
    p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs ≤ (p + q) ^ 2 * boundary := by
  rw [energy a b p q hs ht boundary hss htt hst]
  have h : 0 ≤ ∑ v, (q * a v - p * b v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  linarith only [h, show p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs =
    q ^ 2 * hs + p ^ 2 * ht by ring]

/-- A nonempty union of components with nonnegative surplus occupies strictly
more than half of all vertices if the total surplus is positive. -/
theorem majority_of_closed_cut {p q hs ht : ℤ} (hp : 0 < p) (hs0 : 0 ≤ hs)
    (htotal : 0 < hs + ht)
    (hcut : p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs ≤ 0) : q < p := by
  by_contra! h
  have hpositive := mul_pos (sq_pos_of_pos hp) htotal
  have hnonnegative : 0 ≤ (q - p) * (p + q) * hs :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by omega)) hs0
  omega

end Erdos552.LeaveCut

#print axioms Erdos552.LeaveCut.energy
#print axioms Erdos552.LeaveCut.boundary_bound
#print axioms Erdos552.LeaveCut.majority_of_closed_cut
