import Init

namespace Erdos132.IntegerPolynomialTape

abbrev Row := List Int

abbrev Table := List Row

def clean : Row→Row
  | [] => []
  | c::r =>
    let t:=clean r
    if c=0 ∧ t=[] then [] else c::t

def add : Row→Row→Row
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def scale (c : Int) (p : Row) : Row := p.map (c*·)

def neg (p : Row) : Row := scale (-1) p

def mul : Row→Row→Row
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)

def plus : Table→Table→Table
  | [],q => q
  | p,[] => p
  | a::p,b::q => add a b::plus p q

def minus (p q : Table) : Table := plus p (q.map neg)

def timesRow (a : Row) (q : Table) : Table := q.map (mul a)

def times : Table→Table→Table
  | [],_ => []
  | a::p,q => plus (timesRow a q) ([]::times p q)

def multiples (modulus : Row) : Table→Table→Bool
  | [],[]=>true
  | a::p,b::q=>decide (clean a=clean (mul modulus b)) && multiples modulus p q
  | _,_=>false

def propose (modulus : Row) : Nat→Row→Row
  | 0,_ => []
  | n+1,input =>
    let r:=clean input
    if r=[] ∨ modulus=[] ∨ r.length<modulus.length then []
    else
      let leading:=r.getLast?.getD 0
      let term:=List.replicate (r.length-modulus.length) 0 ++ [leading]
      add term (propose modulus n (add r (neg (mul modulus term))))

def identical (modulus : Row) (a b : Table) : Bool :=
  let delta:=minus a b
  multiples modulus delta (delta.map fun r=>propose modulus r.length r)

structure Dual where
  u : Table
  v : Table
  lam : Row
  inverse : Row
  integer : Int
  deriving Repr, Inhabited

def dualCheck (modulus : Row) (f e : Table) (a : Dual) : Bool :=
  decide (a.integer≠0) &&
    identical modulus (plus (times a.u f) (times a.v e)) [a.lam] &&
    identical modulus [mul a.lam a.inverse] [[a.integer]]

end Erdos132.IntegerPolynomialTape

namespace Erdos132.FourSpokeTapeChart
open Erdos132.IntegerPolynomialTape

def zp (j : Nat) : Row := List.replicate j 0 ++ [1]

def phase : Table := [[],[1]]

def one : Row := [1]

def rowSub (a b : Row) : Row := add a (neg b)

def scalar (a : Row) : Table := [a]

def delta (m h : Nat) : Row := rowSub one (zp (m-h))

def front (h : Nat) : Row := rowSub one (zp h)

def den (m : Nat) : Row :=
  rowSub (mul (delta m 1) (front 2)) (mul (front 1) (delta m 2))

def hue (m h : Nat) : Table :=
  if h<m/2 then times (scalar (rowSub (rowSub [2] (zp (h+1))) (zp (m-(h+1))))) phase
  else minus (plus (scalar (neg (zp (m-(h-m/2))))) (times (scalar [2]) phase))
    (times (scalar (zp (h-m/2))) (times phase phase))

def cx (m i j k : Nat) : Table := minus (times (minus (hue m j) (hue m i)) (scalar (front 2)))
    (times (minus (hue m k) (hue m i)) (scalar (front 1)))

def cy (m i j k : Nat) : Table := minus (times (minus (hue m k) (hue m i)) (scalar (delta m 1)))
    (times (minus (hue m j) (hue m i)) (scalar (delta m 2)))

def sx (m t : Nat) : Table :=
  if t<m then times (scalar (mul (den m) (zp t))) phase
  else times (scalar (mul (den m) (zp (t-m)))) (times phase phase)

def sy (m t : Nat) : Table :=
  if t<m then times (scalar (mul (den m) (zp (m-t)))) phase
  else scalar (mul (den m) (zp (m-(t-m))))

def equation (m i j k t h : Nat) : Table :=
  minus (times (minus (cx m i j k) (sx m t)) (minus (cy m i j k) (sy m t)))
    (times (times (scalar (mul (den m) (den m))) phase) (hue m h))

def center (m i j k : Nat) : Table := times (cx m i j k) (cy m i j k)

def outside (m i j k : Nat) : Table :=
  minus (center m i j k) (times (times (scalar (den m)) phase) (times (scalar (den m)) phase))

inductive Cut
  | zero | linear (j : Nat) | negative (j : Nat) | square (j : Nat)
  deriving Repr, Inhabited

def cut : Cut→Table
  | .zero => phase
  | .linear j => minus phase (scalar (zp j))
  | .negative j => plus phase (scalar (zp j))
  | .square j => minus (times phase phase) (scalar (zp j))

def cuts : List Cut→Table
  | []=>scalar one
  | a::as=>times (cut a) (cuts as)

end Erdos132.FourSpokeTapeChart

namespace Erdos132.FourSpokeTapeChart
open Erdos132.IntegerPolynomialTape

structure HueDecision where
  e : Table
  dual : Dual
  deriving Repr, Inhabited

inductive Evidence
  | center | unit
  | constant (factors : List Cut) (g : Table) (inverse : Row) (integer : Int)
  | fourth (factors : List Cut) (g : Table) (site : Nat) (choices : Array HueDecision)
  deriving Repr, Inhabited

def accepted (m : Nat) (modulus : Row) (i j k : Nat) (evidence : Evidence) : Bool :=
  let original:=equation m i j k 0 i
  match evidence with
  | .center => identical modulus (center m i j k) []
  | .unit => identical modulus (outside m i j k) []
  | .constant ls g inv c =>
    identical modulus original (times (cuts ls) g) &&
       (decide (c≠0) && identical modulus (times g [inv]) [[c]])
  | .fourth ls g site rows =>
    identical modulus original (times (cuts ls) g) &&
       (decide (site<m) && (List.range (m+m/2)).all (fun h=>
         let d:=rows[h]!
         identical modulus (equation m i j k site h) d.e && dualCheck modulus g d.e d.dual))

end Erdos132.FourSpokeTapeChart
