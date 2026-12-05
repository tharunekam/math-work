import Std

namespace CayleyGrowth.OddCongruenceTrace

theorem determinant_expansion (n a b c d : Int)
    (h : (1 + n*a)*(1 + n*d) - (n*b)*(n*c) = 1) :
    (1 + n*a) + (1 + n*d) = 2 + n*n*(b*c - a*d) := by
  grind

theorem even_trace_multiplier {n k t : Int} (hn : n % 2 = 1)
    (ht : t % 2 = 0) (h : t = 2 + n*n*k) : 2 ∣ k := by
  obtain ⟨q,hq⟩ : ∃ q : Int, n = 2*q + 1 := ⟨n / 2, by omega⟩
  have hmul : n*n*k = 2*((2*q*q + 2*q)*k) + k := by grind
  omega

/-- A determinant-one integer lift of the identity with even trace at an odd
level has trace congruent to two modulo twice the square of that level. -/
theorem trace_identity_class {n a b c d : Int} (hn : n % 2 = 1)
    (hdet : (1 + n*a)*(1 + n*d) - (n*b)*(n*c) = 1)
    (heven : ((1 + n*a) + (1 + n*d)) % 2 = 0) :
    ∃ z : Int, (1 + n*a) + (1 + n*d) = 2 + 2*(n*n)*z := by
  have h := determinant_expansion n a b c d hdet
  obtain ⟨z,hz⟩ := even_trace_multiplier hn heven h
  exact ⟨z, by grind⟩

theorem trace_gap {m z : Int} (hm : 0 < m) (hz : z ≠ 0) :
    2*m - 2 ≤ 2 + 2*m*z ∨ 2 + 2*m*z ≤ -(2*m - 2) := by
  by_cases hp : 0 < z
  · left
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
      (show 0 ≤ 2*m by omega)
    omega
  · right
    have h := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega)
      (show 0 ≤ 2*m by omega)
    omega

end CayleyGrowth.OddCongruenceTrace

#print axioms CayleyGrowth.OddCongruenceTrace.trace_identity_class
#print axioms CayleyGrowth.OddCongruenceTrace.trace_gap
