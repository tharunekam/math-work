module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas
public section
namespace SunA154258.PrimeGapWindows

/-- Every shift up to p passes the squared additive cutoff when
q-p+1 is at most twice the width. -/
theorem pair_passes {p q h d : Nat} (shift : h ≤ p)
    (gap : q+1 ≤ p+2*d) : p*q+h ≤ (p+d)^2 := by
  have prod := Nat.mul_le_mul_left p gap
  simp only [Nat.pow_two, Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one] at prod ⊢
  rw [Nat.mul_comm d p]
  omega

/-- The translated intervals for consecutive prime products are disjoint.
Only the order of the three numbers is needed. -/
theorem products_ordered {p q t h k : Nat} (ordered : p ≤ q) (incr : p<t)
    (left : h ≤ p) (right : 2 ≤ k) : p*q+h < q*t+k := by
  have step : p+1 ≤ t := by omega
  have prod := Nat.mul_le_mul_right q step
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t q] at prod
  omega

#print axioms pair_passes
#print axioms products_ordered
end SunA154258.PrimeGapWindows
