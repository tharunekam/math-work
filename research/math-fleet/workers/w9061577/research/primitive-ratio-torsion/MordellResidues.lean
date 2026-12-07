import Std

namespace W9061577.MordellResidues

abbrev Affine := Nat × Nat
abbrev Point := Option Affine

def minusMod (p a b : Nat) := (a+(p-b%p))%p
def invMod (p a : Nat) := (a%p)^(p-2)%p

def onCurve (p : Nat) (a : Affine) : Bool :=
  a.2^2%p == (a.1^3+(13173%p)^2)%p

def points (p : Nat) : List Affine :=
  (List.range p).flatMap fun x => ((List.range p).map fun y => (x,y)).filter (onCurve p)

def add (p : Nat) : Point → Point → Point
  | none,Q => Q
  | P,none => P
  | some (x,y),some (u,v) =>
    if x==u && (y+v)%p==0 then none else
      let slope := if x==u then (3*x^2*invMod p (2*y))%p
        else (minusMod p v y * invMod p (minusMod p u x))%p
      let z := minusMod p (slope^2) (x+u)
      some (z,minusMod p (slope*(minusMod p x z)) y)

def pointOrder (p : Nat) (P : Point) : Nat := Id.run do
  let mut curr : Point := none
  for k in List.range (p+1) do
    curr := add p curr P
    if curr.isNone then return k+1
  return 0

def admissible (p : Nat) (P : Affine) : Bool :=
  (List.range p).any fun z =>
    let z2 := z^2%p
    if z2 != (36*P.1+3)%p then false else
    let denPart := minusMod p (z2+27*(210768%p)^2) 4
    if z==0 || denPart==0 then true else
    let q := (minusMod p (864*P.2+4*z*z2) (18*z)*invMod p (2*z*z2*denPart))%p
    let spread := (minusMod p (4*q) 1*invMod p 3)%p
    (List.range p).any fun w => w^2%p==spread

def chartOrders (p : Nat) : List (Affine × Nat) :=
  ((points p).filter (admissible p)).map fun a => (a,pointOrder p (some a))

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem table_23 : chartOrders 23 = [((0,6),3),((0,17),3),((4,10),24),((4,13),24),((10,1),24),((10,22),24),((22,9),24),((22,14),24)] := by decide +kernel

theorem table_71 : chartOrders 71 = [((2,23),72),((2,48),72),((9,16),72),((9,55),72),((13,34),36),((13,37),36),((23,11),72),((23,60),72),((39,22),72),((39,49),72),((54,9),72),((54,62),72),((69,4),12),((69,67),12)] := by decide +kernel

theorem generatorOrders23 :
    [pointOrder 23 (some (9,12)),pointOrder 23 (some (0,17)),pointOrder 23 (some (0,17))] =
      [12,3,3] := by decide +kernel

theorem generatorOrders71 :
    [pointOrder 71 (some (7,56)),pointOrder 71 none,pointOrder 71 (some (0,38))] =
      [4,1,3] := by decide +kernel

theorem independent_mod_31 :
    let doubles := none :: ((points 31).map fun a => add 31 (some a) (some a))
    some (16,16) ∉ doubles ∧ some (27,23) ∉ doubles ∧ some (13,0) ∉ doubles := by
  decide +kernel

end W9061577.MordellResidues
