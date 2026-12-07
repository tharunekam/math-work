module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.Data.Nat.Lemmas
public section
namespace SunA154258.AdditiveCutoff

/-- A surviving odd product in a one-unit square-root interval is a square.
Both factor parities are expressed as natural remainders. -/
theorem unit_gap {p q h : Nat} (ordered : p ≤ q) (podd : p % 2 = 1)
    (qodd : q % 2 = 1) (eligible : 2 ≤ h) (cut : p*q+h ≤ (p+1)^2) :
    q = p := by
  by_cases equal : q = p
  · exact equal
  · have gap : p+2 ≤ q := by omega
    have product := Nat.mul_le_mul_left p gap
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.mul_two] at cut product
    omega

/-- On a square residual, the one-unit test includes exactly one more shift
than the integer-shell test with strict upper square boundary. -/
theorem unit_square_endpoints (p h : Nat) :
    (p^2+h ≤ (p+1)^2 ↔ h ≤ 2*p+1) ∧ (p^2+h < (p+1)^2 ↔ h ≤ 2*p) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The cleared reciprocal-root cutoff for n=p²+h at displacement a/(b√n)
is a linear test in h after multiplying by n. This identity requires only
a≤bn, so all quantities here are ordinary natural numbers. -/
theorem critical_clear {p h n a b : Nat} (shape : p^2+h=n)
    (nonneg : a ≤ b*n) :
    ((b*n-a)^2 ≤ b^2*p^2*n) ↔ b^2*n*h+a^2 ≤ 2*a*b*n := by
  have decomp : (b*n-a)+a=b*n := Nat.sub_add_cancel nonneg
  have expand := congrArg (fun x : Nat => x^2) decomp
  have cross := congrArg (fun x : Nat => a*x) decomp
  have factor := congrArg (fun x : Nat => b^2*n*x) shape
  simp only [Nat.pow_two, Nat.two_mul, Nat.add_mul, Nat.mul_add] at expand cross factor ⊢
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at expand cross factor ⊢
  omega

#print axioms unit_gap
#print axioms unit_square_endpoints
#print axioms critical_clear
end SunA154258.AdditiveCutoff
