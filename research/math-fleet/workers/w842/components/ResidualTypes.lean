import Init

-- Literal declaration slices of the authenticated W253 source for a core-only replay.
namespace OMA.EricksonBoundary
structure MarkedCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  r : Nat
  s : Nat
  qa : Bool
  qb : Bool
deriving Inhabited

def sideLo (q : Bool) (n r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else i+r-n

def sideHi (q : Bool) (r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else min i r

def markedEntry (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      let lo := i*j+sideLo w.qa w.a w.r i+sideLo w.qb w.b w.s j+1
      let hi := i*j+sideHi w.qa w.r i+sideHi w.qb w.s j+1
      decide (w.m < lo ∨ hi < w.m)

structure HomogeneousCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  innerA : Nat
  tailA : Nat
  innerB : Nat
  tailB : Nat
  between : Nat
deriving Inhabited

def pickMode (mode count : Nat) : Nat :=
  if mode=0 then 0 else if mode=1 then min 1 count else count

def homogeneousColors (w : HomogeneousCase) (i j : Nat) : Nat :=
  1 + pickMode w.innerA (i*(i-1)/2) + pickMode w.tailA i +
  pickMode w.innerB (j*(j-1)/2) + pickMode w.tailB j + pickMode w.between (i*j)

def homogeneousEntry (w : HomogeneousCase) : Bool :=
  decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      decide (homogeneousColors w i j ≠ w.m)

end OMA.EricksonBoundary
