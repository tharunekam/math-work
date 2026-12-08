import FieldSpoke
import FieldReparam

namespace Erdos132.FieldReparam
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)

def monicCoefficients : Modulus → List Int
  | .linear a => [a,1]
  | .quadratic a b => [a,b,1]
  | .cubic a b c => [a,b,c,1]
  | .quartic a b c d => [a,b,c,d,1]

def reducedCoefficients (m : Modulus) (v : V) : List Int :=
  match m with
  | .linear _ => [v.a]
  | .quadratic _ _ => [v.a,v.b]
  | .cubic _ _ _ => [v.a,v.b,v.c]
  | .quartic _ _ _ _ => [v.a,v.b,v.c,v.d]

def «matches» (r : Change) (m : Model) : Bool :=
  decide (r.normalized=monicCoefficients m.m ∧ r.newPalette=m.palette.map (reducedCoefficients m.m))

end Erdos132.FieldReparam
