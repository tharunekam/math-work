module
prelude
public import Init
public section

namespace Erdos132.PolygonObserverIdentity
abbrev P := List Int
def plus : P→P→P
  | [], q => q
  | p, [] => p
  | x::p,y::q => (x+y)::plus p q
def scale (c : Int) (p : P) : P := p.map (c*·)
def minus (p q : P) : P := plus p (scale (-1) q)
def mul : P→P→P
  | [],_ => []
  | x::p,q => plus (scale x q) (0::mul p q)
def power (p : P) : Nat→P
  | 0 => [1]
  | n+1 => mul p (power p n)
def zero : P→Bool
  | [] => true
  | x::p => x==0 && zero p
def same : P→P→Bool
  | [],q => zero q
  | p,[] => zero p
  | x::p,y::q => x==y && same p q
def combination : List P→List P→P
  | p::ps,q::qs => plus (mul p q) (combination ps qs)
  | _,_ => []
structure Certificate where
  exponent : Nat
  denominator : Int
  quotient : P
  coefficients : List P
  deriving Repr
def checked (banned : P) (inputs : List P) : Option Certificate→Bool
  | none => zero banned
  | some c => c.denominator!=0 && same
      (mul c.quotient (combination c.coefficients inputs))
      (scale c.denominator (power banned c.exponent))

end Erdos132.PolygonObserverIdentity
