import Mathlib

namespace Erdos552

open scoped BigOperators

private theorem packing_abs_le_sq (x : ℤ) : |x| ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases h : x = 0
    · simp [h]
    · have h1 : 1 ≤ x := by omega
      nlinarith only [mul_nonneg hx (show 0 ≤ x - 1 by omega)]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have h1 : x ≤ -1 := by omega
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega)
      (show x + 1 ≤ 0 by omega)]

/-- The energy of a block controls its prescribed sum after one
specified coordinate has been removed. -/
theorem parity_packing_block {V : Type*} (S : Finset V) (z : V → ℤ)
    (y u : ℤ) (hs : (∑ v ∈ S, z v) = u - y) :
    y^2 + |u - y| ≤ y^2 + ∑ v ∈ S, (z v)^2 := by
  classical
  have hp : (∑ v ∈ S, |z v|) ≤ ∑ v ∈ S, (z v)^2 :=
    Finset.sum_le_sum fun v _ => packing_abs_le_sq (z v)
  have hpos : (∑ v ∈ S, z v) ≤ ∑ v ∈ S, |z v| :=
    Finset.sum_le_sum fun v _ => le_abs_self (z v)
  have hneg : (∑ v ∈ S, -z v) ≤ ∑ v ∈ S, |z v| :=
    Finset.sum_le_sum fun v _ => neg_le_abs (z v)
  rw [Finset.sum_neg_distrib, hs] at hneg
  rw [hs] at hpos
  by_cases h : 0 ≤ u - y
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_neg (lt_of_not_ge h)]
    omega

/-- For a norm-two root with sign e, cross moment k determines the
inside endpoint once the common outside coordinate x is known. -/
theorem parity_packing_endpoint (e x y k : ℤ)
    (he : e = 1 ∨ e = -1) (hk : k = e * (x - y)) :
    y = x - e * k := by
  rcases he with he | he <;> subst e <;> simp at hk ⊢ <;> omega

/-- Scalar separating pattern: the exceptional column of energy six
cannot meet even the unassigned cluster budget. -/
theorem parity_packing_six (x : ℤ) :
    8 ≤ x^2 + 2 * ((x-1)^2 + |x-1|) +
      2 * ((x+1)^2 + |x+1|) + 4 * (x^2 + |x|) := by
  by_cases h : x = 0
  · norm_num [h]
  · have hx : 1 ≤ x^2 := by
      by_cases hp : 1 ≤ x
      · nlinarith only [mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ x+1 by omega)]
      · nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show x-1 ≤ 0 by omega) (show x+1 ≤ 0 by omega)]
    nlinarith only [hx, abs_nonneg (x-1), abs_nonneg (x+1), abs_nonneg x]

end Erdos552

#print axioms Erdos552.parity_packing_block
#print axioms Erdos552.parity_packing_endpoint
#print axioms Erdos552.parity_packing_six
