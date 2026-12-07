import Mathlib

namespace Erdos132.CircleSpokeTable

structure Row where
  order : Nat
  prime : Nat
  generator : Nat
  upper : Nat
deriving DecidableEq, Repr

/-- The conjugate coordinates of the vertices are powers of a primitive unit
and its inverse. Positive primitive chord lengths form their own finite list. -/
def sites (s : Row) : List (Nat × Nat) :=
  (List.range s.order).map fun j =>
    (s.generator^j % s.prime, s.generator^(s.order-j) % s.prime)

def lengthCode (p x y u v : Nat) : Nat :=
  (1+x*y+2*p*p-(x*v+y*u)) % p

def pinnedCode (p x old : Nat) : Nat :=
  (1+old*((x+p-1) % p)^(p-2)) % p

def check (s : Row) : Bool := Id.run do
  let p := s.prime
  let V := sites s
  let old := ((V.drop 1).take (s.order/2)).map fun q => lengthCode p 1 1 q.1 q.2
  let chord := ((List.range p).map (fun d => old.contains d)).toArray
  let onRoot := ((List.range p).map fun x => (V.map Prod.fst).contains x).toArray
  if !(decide (Nat.Prime p)) || !(decide (3 < p)) || decide (p ≤ s.order) then return false
  if (V.map Prod.fst).eraseDups.length != s.order || s.generator^s.order % p != 1 then return false
  if old.contains 0 || old.eraseDups.length != s.order/2 then return false
  for d in old do
    for x in List.range p do
      if x != 1 then
        let y := pinnedCode p x d
        if !((x==0 && y==0) || (onRoot[x]! && x*y%p==1)) then
          let count := V.foldl (fun acc q =>
            if chord[lengthCode p x y q.1 q.2]! then acc+1 else acc) 0
          if s.upper < count then return false
  return true

/-- Exhaust the possible cardinalities for this row, retaining the named hexagon.
The bound n<2t follows from h≤t and 2n<3h. -/
def cardinalities (s : Row) : Bool := Id.run do
  for n in List.range (2*s.order+1) do
    for h in List.range (s.order+1) do
      if decide (5 ≤ n ∧ h < n ∧ 2*n < 3*h ∧ s.order ≤ n) then
        if !(decide (s.upper+2*(n/2-s.order/2)<h)) then
          if !(n==8 && h==6 && s.order==6 && decide (s.upper ≤ 4)) then return false
  return true

def certified (s : Row) : Bool := check s && cardinalities s

end Erdos132.CircleSpokeTable
