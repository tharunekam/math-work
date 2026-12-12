import Mathlib

namespace Erdos552

/-- A zero-diagonal block with symmetric support and vanishing two-minors vanishes. -/
theorem partial_twin_rank_one_block {ι : Type*} (B : ι → ι → ℚ)
    (hd : ∀ i, B i i = 0)
    (hs : ∀ i j, B i j = 0 ↔ B j i = 0)
    (hm : ∀ i j, B i j * B j i = B i i * B j j) :
    ∀ i j, B i j = 0 := by
  intro i j
  have h := hm i j
  rw [hd i, hd j, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact (hs i j).mpr h

/-- Two nonzero signed binary columns of a rank-one matrix align up to sign. -/
theorem partial_twin_column_alignment (a b x y : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hm : a*y = b*x) : y = (a*b)*x := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    subst a <;> subst b <;> linarith

/-- A one-column leakage requires a large exceptional set. -/
theorem partial_twin_single_column (d b e c : ℤ)
    (hc : c = 0 ∨ c = -1) (hd : d = c^2+b) (he : 2*b ≤ e) :
    2*(d-1) ≤ e := by
  rcases hc with h | h <;> subst c <;> norm_num at hd <;> omega

/-- If only two exceptional vertices can touch the paired set, a small exterior is exactly those two. -/
theorem partial_twin_two_exceptions (d e : ℕ) (he : 2 ≤ e)
    (hsmall : e ≤ d) (hother : 2 < e → d < e) : e = 2 := by
  by_contra h
  exact (not_lt_of_ge hsmall) (hother (by omega))

/-- An odd contrast dimension and exclusion of rank one force at least three leakage dimensions. -/
theorem partial_twin_odd_rank_gap (r h e n : ℕ)
    (hr : r % 2 = 1) (hk : (r-h) % 2 = 0) (hle : h ≤ r)
    (hone : h ≠ 1) (hcap : h ≤ e+n) : 3 ≤ h ∧ 3 ≤ e+n := by
  omega

/-- The Frobenius ledger controls single blocks, exterior edges and defective fibers. -/
theorem partial_twin_capacity (d h s x f z : ℝ)
    (hx : 0 ≤ x) (hledger : s+x=2*z) (hnorm : z≤d*h)
    (hf : 2*f≤2*s+x) :
    s+x≤2*d*h ∧ f≤2*d*h := by
  constructor <;> linarith

end Erdos552

#print axioms Erdos552.partial_twin_rank_one_block
#print axioms Erdos552.partial_twin_column_alignment
#print axioms Erdos552.partial_twin_single_column
#print axioms Erdos552.partial_twin_two_exceptions
#print axioms Erdos552.partial_twin_odd_rank_gap
#print axioms Erdos552.partial_twin_capacity
