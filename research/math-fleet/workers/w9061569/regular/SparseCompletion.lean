import Mathlib

open scoped BigOperators

namespace Erdos552

/-- A commuting error supported on a finite row set vanishes if each
    supported index has a private witness outside that set. -/
theorem sparse_commutator_rigidity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B E : ι → ι → ℤ) (S : Finset ι)
    (hs : ∀ i j, i ∉ S → E i j = 0)
    (hc : ∀ i j, (∑ k, B i k * E k j) = ∑ k, E i k * B k j)
    (hw : ∀ i ∈ S, ∃ x ∉ S, B x i = 1 ∧
      ∀ k ∈ S, k ≠ i → B x k = 0) :
    ∀ i j, E i j = 0 := by
  classical
  intro i j
  by_cases hi : i ∈ S
  · obtain ⟨x, hx, hxi, hxk⟩ := hw i hi
    have hsum : (∑ k, B x k * E k j) = B x i * E i j := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        by_cases hk : k ∈ S
        · rw [hxk k hk hki, zero_mul]
        · rw [hs k j hk, mul_zero]
      · simp
    have hr : (∑ k, E x k * B k j) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hs x k hx, zero_mul]
    have h := hc x j
    rw [hsum, hr, hxi, one_mul] at h
    exact h
  · exact hs i j hi

/-- The private-neighbor capacity yields a linear, rather than quadratic,
    gap in the total ordered positive codegree defect. -/
theorem sparse_completion_linear_gap (d m p pi : ℤ)
    (hm : m ≤ p) (hp : pi + m - 1 ≤ p)
    (hd : d ≤ 2*m-1+pi) : d ≤ 2*p := by omega

/-- Leave degree balance in a graph with independent low vertices,
    after allowing repeated codegrees. -/
theorem completion_leave_balance (q cross lowErr highErr internal : ℤ)
    (hl : cross = q*(q+1)+lowErr)
    (hh : cross+2*internal=q*(q+1)+highErr) :
    2*internal = highErr-lowErr := by linarith

theorem completion_excess_parameter (t s a z : ℤ)
    (h : a=s-t^2-1) (hz : z=s-1-t-a) :
    z=t*(t-1) := by linarith

/-- Exact saturation of the heavy-neighborhood incidence capacity. -/
theorem completion_hub_saturation (q t m e : ℤ)
    (hm : m ≤ q*(q-t)) (he : q*(q-1)-e=m)
    (h : e ≤ q*(t-1)) : m=q*(q-t) ∧ e=q*(t-1) := by
  constructor <;> nlinarith

end Erdos552

#print axioms Erdos552.sparse_commutator_rigidity
#print axioms Erdos552.sparse_completion_linear_gap
#print axioms Erdos552.completion_leave_balance
#print axioms Erdos552.completion_excess_parameter
#print axioms Erdos552.completion_hub_saturation
