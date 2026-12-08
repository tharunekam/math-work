import Std

namespace Erdos132.PolygonPaletteSmall

structure Root where
  order : Nat
  modulus : Nat
  value : Nat
  deriving DecidableEq, Repr

def roots : List Root := [
  ⟨8,17,2⟩, ⟨16,17,3⟩, ⟨9,19,4⟩, ⟨10,11,2⟩,
  ⟨20,41,2⟩, ⟨11,23,2⟩, ⟨12,13,2⟩, ⟨24,73,7⟩,
  ⟨13,53,10⟩, ⟨14,29,4⟩, ⟨28,29,2⟩, ⟨15,31,7⟩]

def rootOK (r : Root) : Bool :=
  2 ≤ r.modulus && (List.range (r.modulus-2)).all (fun j => r.modulus%(j+2) != 0) &&
  r.value^r.order%r.modulus == 1 && (List.range (r.order-1)).all
    (fun i => r.value^(i+1)%r.modulus != 1)

def trace (r : Root) (j : Nat) : Nat :=
  (r.value^j+r.value^(r.order-j))%r.modulus

def removeRow (a : List Nat) (i : Nat) : List Nat := a.take i ++ a.drop (i+1)

/-- The numerator and denominator of the radial scale are the respective first trace gaps. -/
def checkRows (r : Root) (x y : List Nat) : Bool :=
  let p := r.modulus
  let a := (trace r (y.getD 0 0)+p-trace r (y.getD 1 0))%p
  let b := (trace r (x.getD 0 0)+p-trace r (x.getD 1 0))%p
  let matches := (x.zip y).all fun row =>
    (a*a+b*b*trace r row.2)%p == (b*b+a*b*trace r row.1)%p
  x.length == y.length && 2 ≤ x.length && b != 0 && (!matches || x == y)

/-- Delete one possibly exceptional input level, and one output rank only when needed. -/
def allRanks (r : Root) (inputs ranks : List Nat) : Bool :=
  (List.range inputs.length).all fun i =>
    let x := removeRow inputs i
    if x.length == ranks.length then checkRows r x ranks
    else (List.range ranks.length).all fun j => checkRows r x (removeRow ranks j)

def sizeCases (s : Nat) (even midpoint odd : Root) : Bool :=
  let ranks := (List.range s).map (fun i => i+1)
  let both := 0 :: ranks
  allRanks even both ranks &&
  allRanks midpoint (ranks.map (fun i => 2*i-1)) (ranks.map (fun i => 2*i)) &&
  allRanks odd both ranks && allRanks odd both.reverse ranks &&
  allRanks odd ranks ranks && allRanks odd ranks.reverse ranks

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem prime_primitive_roots : roots.all rootOK = true := by decide +kernel

theorem order_four : sizeCases 4 ⟨8,17,2⟩ ⟨16,17,3⟩ ⟨9,19,4⟩ = true := by decide +kernel

theorem order_five : sizeCases 5 ⟨10,11,2⟩ ⟨20,41,2⟩ ⟨11,23,2⟩ = true := by decide +kernel

theorem order_six : sizeCases 6 ⟨12,13,2⟩ ⟨24,73,7⟩ ⟨13,53,10⟩ = true := by decide +kernel

theorem order_seven : sizeCases 7 ⟨14,29,4⟩ ⟨28,29,2⟩ ⟨15,31,7⟩ = true := by decide +kernel

end Erdos132.PolygonPaletteSmall

#print axioms Erdos132.PolygonPaletteSmall.prime_primitive_roots
#print axioms Erdos132.PolygonPaletteSmall.order_four
#print axioms Erdos132.PolygonPaletteSmall.order_five
#print axioms Erdos132.PolygonPaletteSmall.order_six
#print axioms Erdos132.PolygonPaletteSmall.order_seven
