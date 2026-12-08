import ReflectedSparseCore

namespace Erdos132.GramConsequence
open Erdos132.ReflectedSparse

/-- The newest proved polynomial has index zero. Missing entries denote the zero
polynomial, which cannot create a false vanishing consequence. -/
def read : Nat → List Poly → Poly
  | _, [] => []
  | 0, p :: _ => p
  | i+1, _ :: ps => read i ps

def combination (pool : List Poly) : List (Nat × Poly) → Poly
  | [] => []
  | (i, w) :: ts => add (mul w (read i pool)) (combination pool ts)

def factorProduct : List Poly → Poly
  | [] => constant 1
  | p :: ps => mul p (factorProduct ps)

structure Row where
  scale : Int
  result : Poly
  factors : List Poly
  terms : List (Nat × Poly)

def rowValid (allowed pool : List Poly) (r : Row) : Bool :=
  (decide (r.scale ≠ 0) &&
    (r.factors.all fun p => decide (p ∈ allowed))) &&
    isZero (sub (mul (constant r.scale) (mul (factorProduct r.factors) r.result))
      (combination pool r.terms))

def finalPool (pool : List Poly) : List Row → List Poly
  | [] => pool
  | row :: tail => finalPool (row.result :: pool) tail

def checked (allowed pool : List Poly) : List Row → Bool
  | [] => true
  | row :: tail => rowValid allowed pool row && checked allowed (row.result :: pool) tail

end Erdos132.GramConsequence
