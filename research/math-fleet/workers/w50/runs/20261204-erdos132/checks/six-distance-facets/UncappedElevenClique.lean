import SixPinClique

namespace Erdos132.UncappedEleven
open Erdos132.SixPinClique

def extended (i : Nat) (bank : Bank) : Bank :=
  if i=4 then {bank with pairs := ⟨2586,12882,0⟩::bank.pairs} else bank

def rareHues (b : Bank) (p : State) : List Nat :=
  (List.range 5).filter fun h=>
    let n:=(distances b p).count h
    decide (0<n ∧ n≤11)

def checked (b : Bank) : Bool := (states b 5).all (fun p=>decide (2≤(rareHues b p).length))

theorem two_reached (b : Bank) (ok : checked b=true) (p : State) (real : Reachable b 5 p) :
    2≤(rareHues b p).length := of_decide_eq_true (List.all_eq_true.mp ok p (enumerated real))

end Erdos132.UncappedEleven
#print axioms Erdos132.UncappedEleven.two_reached
