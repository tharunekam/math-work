import ReflectedGramCore

namespace Erdos132.ReflectedSpectrum

open Erdos132.ReflectedSparse (Poly constant mul sub add isZero)
open Erdos132.ReflectedPattern (Factor primeKey table product minor)

structure Equation where
  target : Poly
  scale : Int
  nonzeroFactors : List Factor
  combination : List (Nat × Poly)

def weighted (bank : List Poly) : List (Nat × Poly) → Poly
  | [] => []
  | (i,c)::rest => add (mul c (bank.getD i [])) (weighted bank rest)

def Equation.checked (e : Equation) (bank : List Poly) : Bool :=
  decide (e.scale≠0) && isZero (sub
    (mul (constant e.scale) (mul e.target (product primeKey e.nonzeroFactors)))
    (weighted bank e.combination))

/-- Previously established targets enter the bank before the next equation. -/
def chain (bank : List Poly) : List Equation → Bool
  | [] => true
  | r::rs => r.checked bank && chain (r.target::bank) rs

structure System where
  palette : Nat
  word : Nat
  codes : List Nat
  equations : List Equation

def System.factorBounds (s : System) : Bool :=
  s.equations.all fun r => r.nonzeroFactors.all fun f =>
    decide (f.1 < s.palette ∧ (f.2=0 ∨ (f.2-1 < s.palette ∧ f.1≠f.2-1)))

def System.checked (s : System) : Bool :=
  s.factorBounds && chain (s.codes.map (minor (table 9 s.palette s.word))) s.equations

end Erdos132.ReflectedSpectrum
