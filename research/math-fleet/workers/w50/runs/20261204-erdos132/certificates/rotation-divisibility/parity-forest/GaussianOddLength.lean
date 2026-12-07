import Mathlib

namespace Erdos132.GaussianOddLength

/-- Multiplication by a nonunit Gaussian integer can never shorten a vector below
the Manhattan length of the generator, even when the arguments of the factors differ. -/
theorem large_factor (a b x y : ℤ) (h : 2 ≤ x^2+y^2) :
    |a|+|b| ≤ |a*x-b*y|+|a*y+b*x| := by
  let u := a*x-b*y
  let v := a*y+b*x
  have identity : u^2+v^2 = (a^2+b^2)*(x^2+y^2) := by dsimp [u,v]; ring
  have nonneg : 0 ≤ a^2+b^2 := by positivity
  have lower := mul_le_mul_of_nonneg_left h nonneg
  have upper : (|a|+|b|)^2 ≤ (a^2+b^2)*2 := by
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have final : u^2+v^2 ≤ (|u|+|v|)^2 := by
    nlinarith [sq_abs u,sq_abs v,mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  change |a|+|b| ≤ |u|+|v|
  nlinarith [abs_nonneg a,abs_nonneg b,abs_nonneg u,abs_nonneg v]

theorem nonzero_multiple (a b x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    |a|+|b| ≤ |a*x-b*y|+|a*y+b*x| := by
  by_cases big : 2 ≤ x^2+y^2
  · exact large_factor a b x y big
  have xl : -1 ≤ x := by nlinarith [sq_nonneg y]
  have xu : x ≤ 1 := by nlinarith [sq_nonneg y]
  have yl : -1 ≤ y := by nlinarith [sq_nonneg x]
  have yu : y ≤ 1 := by nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> simp_all [abs_neg,add_comm]

/-- Counts of four quarter-turn steps lift to a Gaussian multiple of a+bi.
This bounds every odd closed walk in the quotient by that principal ideal. -/
theorem walk_bound (a b x y p q r s : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (X : p-q=a*x-b*y) (Y : r-s=a*y+b*x) (odd : Odd (p+q+r+s)) :
    |a|+|b| ≤ p+q+r+s := by
  have ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! both
    rcases both with ⟨rfl,rfl⟩
    simp only [mul_zero,sub_zero,add_zero] at X Y
    obtain ⟨k,hk⟩ := odd
    omega
  have bound := nonzero_multiple a b x y ne
  rw [←X,←Y] at bound
  have pcap : |p-q| ≤ p+q := abs_le.mpr (by constructor <;> omega)
  have rcap : |r-s| ≤ r+s := abs_le.mpr (by constructor <;> omega)
  omega

/-- An even Gaussian modulus forces the parity of every closed walk to be even. -/
theorem even_barrier (a b x y p q r s : ℤ) (even : Even (a+b))
    (X : p-q=a*x-b*y) (Y : r-s=a*y+b*x) : Even (p+q+r+s) := by
  obtain ⟨k,hk⟩ := even
  refine ⟨q+s+k*(x+y)-b*y,?_⟩
  linear_combination X + Y + (x+y)*hk

#print axioms large_factor
#print axioms nonzero_multiple
#print axioms walk_bound
#print axioms even_barrier

end Erdos132.GaussianOddLength
