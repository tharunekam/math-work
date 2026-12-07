import SpectrumDimensions
import FieldPrimitive

namespace Erdos132.FieldReparam.Gram
open Erdos132.ReflectedSparse (Poly add mul sub constant indeterminate isZero)
open Erdos132.ReflectedPattern (primeKey)
open Erdos132.ReflectedSpectrum (System)
open Erdos132.FieldSpoke (Model)

def variableAt (k : Nat) : Poly := indeterminate (primeKey k)

def linear : Nat → List Int → Poly
  | _, [] => []
  | k, c::cs => add (mul (constant c) (variableAt k)) (linear (k+1) cs)

def power (a : Poly) : Nat → Poly
  | 0 => constant 1
  | n+1 => mul (power a n) a

def hom (Z Q : Poly) : Nat → List Int → Poly
  | _, [] => []
  | N, c::cs => add (mul (constant c) (power Q N)) (mul Z (hom Z Q (N-1) cs))

def seed (weights : List Int) (h : Primitive) : Poly :=
  hom (linear 0 weights) (variableAt 0) (h.factor.length-1) h.factor

def prod : List Poly → Poly
  | [] => constant 1
  | p::ps => mul p (prod ps)

def rawPower (h : Primitive) : Nat := h.factor.length-3

def coordinate (weights : List Int) (h : Primitive) (r : Change) (k : Nat) : Poly :=
  let N := rawPower h
  let base := variableAt 0
  sub (hom (mul (constant h.leading) (linear 0 weights)) base (N+1) (r.oldPalette.getD k []))
    (mul (mul (constant h.first) (variableAt k)) (power base N))

def spectrumOK (s : System) (weights : List Int) (choices : List Primitive) : Bool :=
  match s.equations.map (·.target) with
  | [target] => isZero (sub target (prod (choices.map (seed weights))))
  | _ => false

/-- Match both the checked seed and exactly three inferred coordinates.
Coordinate zero uses the measured base, so its required identity is zero. -/
def coordinatesOK (s : System) (prior : Poly) (weights : List Int)
    (h : Primitive) (r : Change) (m : Model) : Bool :=
  let targets : List Poly := []::s.equations.map (·.target)
  decide (s.palette=4 ∧ s.word=m.word ∧ targets.length=4) &&
    isZero (sub prior (seed weights h)) &&
    (List.range 4).all (fun k =>
      decide ((r.oldPalette.getD k []).length≤(rawPower h+1)+1) &&
      isZero (sub (targets.getD k []) (coordinate weights h r k)))

end Erdos132.FieldReparam.Gram
