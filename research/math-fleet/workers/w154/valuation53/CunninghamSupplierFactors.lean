import Init

/-! Algebraic certificates for the competing suppliers in a Cunningham chain.
All variables in the identities are integers. Positivity and properness of the
divisors are supplied separately by the size inequalities in the chain proof. -/
namespace CunninghamSupplierFactors

def geometric (y : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + y * geometric y n

/-- An explicit quotient for the difference of two powers. -/
theorem power_quotient (y : Int) (n : Nat) :
    y^n = 1 + (y-1) * geometric y n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [Int.pow_succ, geometric]
    grind

/-- From a multiple of the terminal offset, obtain a factor of the exponent. -/
theorem terminal_exponent (s d z : Int) (h : s+1 = (d-2)*z) :
    2*s+d = (d-2)*(2*z+1) := by
  grind

/-- A predecessor of the first supplier has divisor 2A+1 when H=1 mod 2A+1. -/
theorem first_predecessor (a h w : Int) (hw : h = 1+(2*a+1)*w) :
    a*(h-3)-1 = (2*a+1)*(a*w-1) := by
  grind

/-- Every non-doubling predecessor on the other path has divisor A−1. -/
theorem chain_predecessor (a d h w : Int) (hw : h = 1+(a-1)*w) :
    a*(1+d*(h-1))-1 = (a-1)*(1+a*d*w) := by
  grind

/-- A quotient for powers of a square when the proposed divisor is y+1. -/
theorem square_power_quotient (y : Int) (n : Nat) :
    (y*y)^n = 1+(y+1)*((y-1)*geometric (y*y) n) := by
  have h := power_quotient (y*y) n
  grind

end CunninghamSupplierFactors
