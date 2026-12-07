import ReflectedSparseCore

namespace Erdos132.ReflectedPattern

open Erdos132.ReflectedSparse (Poly add sub mul constant indeterminate isZero determinant)

/-- The seven hexadecimal digits of a minor encode its base, its three rows,
then its three columns, least significant digit first. -/
def vertex (packed index : Nat) : Nat := (packed >>> (4*index)) % 16

abbrev Factor := Nat × Nat
abbrev WeightedMinor := Nat × Poly

structure Certificate where
  word : Nat
  scale : Int
  factors : List Factor
  terms : List WeightedMinor

/-- A second field of zero selects one variable. A positive second field
subtracts the variable indexed by that field minus one. -/
def factor (key : Nat → Nat) (f : Factor) : Poly :=
  if f.2=0 then indeterminate (key f.1)
  else sub (indeterminate (key f.1)) (indeterminate (key (f.2-1)))

def product (key : Nat → Nat) : List Factor → Poly
  | [] => constant 1
  | f::fs => mul (factor key f) (product key fs)

def minor (table : Nat → Nat → Poly) (packed : Nat) : Poly :=
  determinant (fun a b =>
    let base := vertex packed 0
    let row := vertex packed (a.val+1)
    let col := vertex packed (b.val+4)
    sub (add (table base row) (table base col)) (table row col))

def sumTerms (table : Nat → Nat → Poly) : List WeightedMinor → Poly
  | [] => []
  | (packed,w)::rest => add (mul w (minor table packed)) (sumTerms table rest)

def identityHolds (key : Nat → Nat) (table : Nat → Nat → Poly) (s : Certificate) : Bool :=
  isZero (sub (mul (constant s.scale) (product key s.factors)) (sumTerms table s.terms))

/-- The edge positions are lexicographically ordered upper-triangular pairs.
Each observed label occupies three bits. -/
def digit (n word i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (word >>> (3*(a*(2*n-a-1)/2+(b-a-1)))) % 8

def primeKey (i : Nat) : Nat := [2,3,5,7,11,13,17,19].getD i 0

def table (n k word i j : Nat) : Poly :=
  let a := i % n
  let b := j % n
  if a=b then [] else indeterminate (primeKey (digit n word a b % k))

def factorsValid (k : Nat) (s : Certificate) : Bool :=
  decide (s.scale≠0) && s.factors.all (fun f =>
    decide (f.1 < k ∧ (f.2=0 ∨ (f.2-1 < k ∧ f.1≠f.2-1))))

def checked (n k : Nat) (s : Certificate) : Bool :=
  factorsValid k s && identityHolds primeKey (table n k s.word) s

end Erdos132.ReflectedPattern
