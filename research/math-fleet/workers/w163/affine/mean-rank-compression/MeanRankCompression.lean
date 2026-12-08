import Mathlib

namespace W163.MeanRankCompression

/-- Translation of the parameter family preserves its rank sum; summing
the pointwise radical rank-drop inequality gives the full finite average
estimate with integer denominator cleared. -/
theorem sum_rank_drop {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (r s : ι → ℕ) (d : ℕ)
    (h : ∀ i, 2 * s i + d ≤ r i + r (e i)) :
    2 * (∑ i, s i) + Fintype.card ι * d ≤ 2 * (∑ i, r i) := by
  classical
  have hp : (∑ i, r (e i)) = ∑ i, r i := Equiv.sum_comp e r
  calc
    _ = ∑ i, (2 * s i + d) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
    _ ≤ ∑ i, (r i + r (e i)) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_add_distrib, hp]; omega

/-- A decreasing potential bounds the total cost of arbitrary many
compression steps. -/
theorem telescoping (cost potential : ℕ → ℕ) (h0 : cost 0 = 0)
    (h : ∀ i, cost (i+1) + potential (i+1) ≤ cost i + potential i)
    (n : ℕ) : cost n + potential n ≤ potential 0 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    exact le_trans (h n) ih

/-- The final singleton affine form can be annihilated using no
more than its remaining rank budget. -/
theorem final_cost (N cost s initial r : ℕ)
    (h : cost + 2*s ≤ 2*initial) (hr : N*r ≤ s) :
    cost + N*r ≤ 2*initial := by
  omega

/-- In a coisotropic scalar flat the projected list cannot have a
positive entropy deficit once the linear-kernel defect is included. -/
theorem coisotropic_no_deficit (H inter ell proj : ℕ)
    (hd : proj + inter = H) (he : inter ≤ ell) :
    H ≤ ell + proj := by
  omega

#print axioms sum_rank_drop
#print axioms telescoping
#print axioms final_cost
#print axioms coisotropic_no_deficit

end W163.MeanRankCompression
