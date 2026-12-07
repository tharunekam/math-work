import NineSpectrumCore
import IntegralAnchor

namespace Erdos132.IntegralProjection

open Erdos132.IntegralAnchor (Coeff)
open Erdos132.ReflectedSparse (Poly constant indeterminate add sub mul isZero)
open Erdos132.ReflectedPattern (primeKey)

structure Model where
  trace : Int
  constantTerm : Int
  lengths : List Coeff
  parameter : Option Nat

def Model.D (m : Model) : Int := (m.lengths.getD 0 default).1

def coord (i : Nat) : Poly := indeterminate (primeKey i)

def times (c : Int) (p : Poly) : Poly := mul (constant c) p

def Model.numerator (m : Model) (i : Nat) : Poly :=
  sub (times m.D (coord i)) (times (m.lengths.getD i default).1 (coord 0))

def Model.line (m : Model) (i : Nat) : Poly :=
  match m.parameter with
  | none => m.numerator i
  | some j =>
    sub (times (m.lengths.getD j default).2 (m.numerator i))
        (times (m.lengths.getD i default).2 (m.numerator j))

def Model.quadratic (m : Model) (j : Nat) : Poly :=
  let a := m.numerator j
  let b := times (m.lengths.getD j default).2 (coord 0)
  sub (sub (mul a a) (times m.trace (mul b a))) (times m.constantTerm (mul b b))

def Model.goals (m : Model) : List Poly :=
  (List.range m.lengths.length).map m.line ++
  (match m.parameter with | none => [] | some j => [m.quadratic j])

def Model.validShape (m : Model) : Bool :=
  decide (0<m.D) &&
  match m.parameter with
  | none => m.trace==0 && m.constantTerm==2 && m.lengths.all (fun t => t.2==0)
  | some j => decide (j<m.lengths.length ∧ (m.lengths.getD j default).2≠0)

/-- Each desired identity is a signed integer multiple of a previously
certified projective equation. The multiplier may be zero for a tautology. -/
def align (old : List Poly) : List Poly → List (Nat × Int) → Bool
  | [], [] => true
  | p::ps, (i,k)::ws =>
    isZero (sub p (times k (old.getD i []))) && align old ps ws
  | _, _ => false

def Model.checked (m : Model) (old : List Poly) (w : List (Nat × Int)) : Bool :=
  m.validShape && align old m.goals w

end Erdos132.IntegralProjection
