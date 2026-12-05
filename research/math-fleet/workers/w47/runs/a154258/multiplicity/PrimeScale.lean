module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section

namespace A154258.Multiplicity

/-- An integral Chebyshev bound at exact powers of two. -/
theorem prime_scale (m : ℕ) (hm : 1 ≤ m) :
    2^m ≤ (Nat.primeCounting (2^m) + 2) * m + 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (1 : ℝ) < 2^m := one_lt_pow₀ (by norm_num) (by omega)
  have hge := Chebyshev.pi_ge (2^m)
  push_cast at hge
  have he := (div_le_iff₀ (Real.log_pos hpow)).mp hge
  have hbound : Real.log ((2:ℝ)^m+1) ≤ Real.log (2^(m+1)) := by
    apply Real.log_le_log (by positivity)
    rw [pow_succ]
    linarith
  rw [Real.log_pow] at he hbound
  push_cast at hbound
  have hnat : ((2:ℝ)^m) ≤ (Nat.primeCounting (2^m)+2:ℝ)*m+1 := by
    have hmL : 0 ≤ (m:ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl.le
    apply (le_of_mul_le_mul_right ?_ hl)
    nlinarith only [he,hbound,hmL]
  exact_mod_cast hnat

end A154258.Multiplicity

#print axioms A154258.Multiplicity.prime_scale
