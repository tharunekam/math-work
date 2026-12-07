module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public section

namespace MathFleet.W406.ScaledPrices

/-- The finite charge comparison can be evaluated in natural units.
    The denominator and the candidate are proved positive before cancelling. -/
theorem sufficient (q M : ℕ) (U : Finset ℕ) (weight : ℕ → ℕ) (positive : 0 < M)
    (paid : 2*M ≤ (q-1)*(∑ f∈U,weight f)) :
    (2:ℚ)/((q:ℚ)-1) ≤ ∑ f∈U, (weight f:ℚ)/(M:ℚ) := by
  have large : 1 < q := by
    by_contra h
    have small : q-1=0 := by omega
    rw [small,Nat.zero_mul] at paid
    omega
  have num : (0:ℚ) < (q:ℚ)-1 := sub_pos.mpr (by exact_mod_cast large)
  have den : (0:ℚ) < (M:ℚ) := by exact_mod_cast positive
  have total : (∑ f∈U,(weight f:ℚ)/(M:ℚ)) = (∑ f∈U,(weight f:ℚ))/(M:ℚ) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [total]
  apply (div_le_div_iff₀ num den).2
  have cast : ((2*M:ℕ):ℚ) ≤ (((q-1)*(∑ f∈U,weight f):ℕ):ℚ) := by exact_mod_cast paid
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1≤q),
    Nat.cast_one,Nat.cast_sum,mul_comm] using cast

#print axioms sufficient
end MathFleet.W406.ScaledPrices
