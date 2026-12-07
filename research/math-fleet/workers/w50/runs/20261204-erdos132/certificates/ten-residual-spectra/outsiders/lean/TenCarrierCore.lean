import Init.Data.List.Lemmas
import Init.Data.Array.Lemmas

namespace Erdos132.TenResidualExtensions
structure Carrier where
  word : Nat
  branch : Nat
  sites : Nat
  distance : Array Nat
deriving Repr

def Carrier.hue (c : Carrier) (i j : Nat) : Nat := c.distance.getD (i*c.sites+j) 0

def Carrier.selected (c : Carrier) (mask : Nat) : List Nat :=
  (List.range c.sites).filter (fun i=>decide (i<10) || mask.testBit (i-10))

def Carrier.pairs (c : Carrier) (mask : Nat) : List Nat :=
  let v:=c.selected mask
  v.flatMap (fun i=>v.filterMap (fun j=>if i<j then some (c.hue i j) else none))

def Carrier.active (c : Carrier) (mask : Nat) : List Nat := (c.pairs mask).eraseDups

def Carrier.rare (c : Carrier) (mask : Nat) : List Nat :=
  let vals:=c.pairs mask
  vals.eraseDups.filter (fun h=>decide (vals.count h≤(c.selected mask).length))

def Carrier.good (c : Carrier) : Bool :=
  decide (10≤c.sites ∧ c.sites≤14 ∧ c.distance.size=c.sites*c.sites) &&
  (List.range c.sites).all (fun i=>(List.range c.sites).all (fun j=>
    decide ((c.hue i j=0 ↔ i=j) ∧ c.hue i j=c.hue j i))) &&
  (List.range (2^(c.sites-10))).all (fun mask=>
    decide (10<(c.selected mask).length → (c.active mask).length≤7 → 5≤(c.rare mask).length))

theorem bounded (c : Carrier) (ok : c.good=true) {mask : Nat} (raw : mask<2^(c.sites-10))
    (newSite : 10<(c.selected mask).length) (spectrum : (c.active mask).length≤7) :
    5≤(c.rare mask).length := by
  have tested := (Bool.and_eq_true.mp ok).2
  have answer := of_decide_eq_true (List.all_eq_true.mp tested mask (List.mem_range.mpr raw))
  exact answer newSite spectrum

end Erdos132.TenResidualExtensions
#print axioms Erdos132.TenResidualExtensions.bounded
