import Repeated41Tail1913Certificates

/-! Data and Boolean tests for the finite multiplicative-order certificates. -/

namespace Repeated41CatalogueOrderD20
open Repeated41Tail1913Certificates

inductive Row where
  | two | five | odd (n : Nat) | small (n : Nat) | split (a b : Nat) | exceptional

def oneB (p x n : Nat) : Bool :=
  decide (n < 2^40 ∧ powLoop p x 40 n = 1 % p)

def valid (p : Nat) : Row → Bool
  | .two => decide (p = 2)
  | .five => decide (p = 5)
  | .odd n => decide (2 < p ∧ n % 2 = 1) && oneB p 4 n
  | .small n => decide (0 < n ∧ n < 2657 ∧ 16 % p ≠ 1 % p) && oneB p 16 n
  | .split a b => decide (16 % p ≠ 1 % p ∧ a < 2^40 ∧ b < 2^40) &&
      oneB p 16 (a*b) && !oneB p 16 a && !oneB p 16 b
  | .exceptional => decide (p = 4434496357 ∧ 16 % p ≠ 1 % p) && oneB p 16 369541363

end Repeated41CatalogueOrderD20
