import ConicObserverPolynomials

namespace Erdos132.ConicReduction
open Erdos132.RealRootCover (Coeffs agree add scale mul)

/-- A split carries a nonconstant factor and a proof that this factor
divides a polynomial already known to be nonzero at the physical parameter. -/
structure Removed where
  factor : Coeffs
  select : Nat
  quotient : Coeffs

structure Retained where
  factor : Coeffs
  quotient : Coeffs

structure Reduction where
  raw : Coeffs
  scalar : Int
  removed : List Removed
  retained : List Retained
  out : Coeffs

def prod : List Coeffs → Coeffs
  | [] => [1]
  | x::xs => mul x (prod xs)

def valid (bad : List Coeffs) (R : Reduction) : Bool :=
  decide (R.scalar≠0) &&
  agree R.raw (scale R.scalar (mul (prod (R.removed.map Removed.factor)) (prod (R.retained.map Retained.factor)))) &&
  R.removed.all (fun f=>decide (f.select<bad.length) && agree (bad.getD f.select []) (mul f.factor f.quotient)) &&
  R.retained.all (fun f=>agree R.out (mul f.factor f.quotient))

structure Bezout where
  left : Coeffs
  right : Coeffs
  out : Coeffs
  scalar : Int
  u : Coeffs
  v : Coeffs

def validBezout (B : Bezout) : Bool :=
  decide (B.scalar≠0) &&
    agree (add (mul B.u B.left) (mul B.v B.right)) (scale B.scalar B.out)

end Erdos132.ConicReduction
