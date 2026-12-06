import IntegerHittingCore
import ReflectedGramCore

namespace Erdos132.IntegerGram
open Erdos132.IntegerHitting (Expr)
open Erdos132.ReflectedPattern (Certificate Factor WeightedMinor vertex digit primeKey factorsValid)

/-- The first squared distance can be scaled to one. -/
def colourVar (i : Nat) : Expr := if i=0 then .lit 1 else .var (i-1)

def factor (f : Factor) : Expr :=
  if f.2=0 then colourVar f.1 else .sub (colourVar f.1) (colourVar (f.2-1))

def product : List Factor → Expr
  | [] => .lit 1
  | f::fs => .mul (factor f) (product fs)

def entryTable (n k word i j : Nat) : Expr :=
  let a := i%n
  let b := j%n
  if a=b then .lit 0 else colourVar (digit n word a b % k)

def determinant (m : Fin 3 → Fin 3 → Expr) : Expr :=
  .add (.sub (.mul (m 0 0) (.sub (.mul (m 1 1) (m 2 2)) (.mul (m 1 2) (m 2 1))))
             (.mul (m 0 1) (.sub (.mul (m 1 0) (m 2 2)) (.mul (m 1 2) (m 2 0)))))
       (.mul (m 0 2) (.sub (.mul (m 1 0) (m 2 1)) (.mul (m 1 1) (m 2 0))))

def minor (d : Nat → Nat → Expr) (code : Nat) : Expr :=
  determinant fun a b =>
    let o := vertex code 0
    let i := vertex code (a.val+1)
    let j := vertex code (b.val+4)
    .sub (.add (d o i) (d o j)) (d i j)

def primeOrder (p z : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 => if z%p=0 then primeOrder p (z/p) fuel + 1 else 0

def power (f : Expr) : Nat → Expr
  | 0 => .lit 1
  | d+1 => .mul f (power f d)

def monomial (z : Nat) : Expr :=
  (List.range 8).foldl (fun old i =>
    let e := primeOrder (primeKey i) z (z.log2+1)
    if e=0 then old else .mul old (power (colourVar i) e)) (.lit 1)

def multiplier : Erdos132.ReflectedSparse.Poly → Expr
  | [] => .lit 0
  | (z,c)::rest => .add (.mul (.lit c) (monomial z)) (multiplier rest)

def rhs (d : Nat → Nat → Expr) : List WeightedMinor → Expr
  | [] => .lit 0
  | (code,w)::rest => .add (.mul (multiplier w) (minor d code)) (rhs d rest)

def expression (n k : Nat) (s : Certificate) : Expr :=
  .sub (.mul (.lit s.scale) (product s.factors)) (rhs (entryTable n k s.word) s.terms)

def checked (n k : Nat) (s : Certificate) : Bool :=
  factorsValid k s && (expression n k s).checked

end Erdos132.IntegerGram
