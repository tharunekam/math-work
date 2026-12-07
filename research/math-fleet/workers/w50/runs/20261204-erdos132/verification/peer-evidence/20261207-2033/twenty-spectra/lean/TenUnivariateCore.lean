import SpectrumDimensions

namespace Erdos132.TenUnivariate
open Erdos132.ReflectedSparse (Poly constant indeterminate add sub mul isZero)
open Erdos132.ReflectedPattern (primeKey)

/-- Homogenization of a constant-coefficient-first polynomial. -/
def power (p : Poly) : Nat → Poly
  | 0 => constant 1
  | n+1 => mul p (power p n)

def homogeneous (t u : Poly) : List Int → Poly
  | [] => []
  | c::cs => add (mul (constant c) (power u cs.length)) (mul t (homogeneous t u cs))

structure Row where
  coefficients : List Int
  denominator : Int
  target : Nat
  multiplier : Int

structure Model where
  generator : Nat
  root : Row
  lengths : List Row

def hue (i : Nat) : Poly := indeterminate (primeKey i)

def rootLaw (g : Nat) (row : Row) : Poly :=
  homogeneous (hue g) (hue 0) row.coefficients

def lengthLaw (g i : Nat) (row : Row) : Poly :=
  sub (rootLaw g row) (mul (constant row.denominator)
    (mul (hue i) (power (hue 0) (row.coefficients.length-2))))

def link (bank : List Poly) (row : Row) (law : Poly) : Bool :=
  decide (row.target < bank.length ∧ 0 < row.denominator ∧ 2 ≤ row.coefficients.length) &&
    isZero (sub law (mul (constant row.multiplier) (bank.getD row.target [])))

def Model.checked (m : Model) (bank : List Poly) : Bool :=
  link bank m.root (rootLaw m.generator m.root) &&
  (List.range m.lengths.length).all (fun i =>
    match m.lengths[i]? with
    | none => false
    | some r => link bank r (lengthLaw m.generator i r))

end Erdos132.TenUnivariate
