import Std.Tactic.BVDecide.LRAT.Checker

/-! The canonical 278-site arithmetic geometry together with a witness selecting one forbidden parity cube. -/
namespace Green17Projected
open Std.Tactic.BVDecide.LRAT

abbrev Clause := List (Nat × Bool)
def geometry (m : Nat) (pol : Bool) : List Clause :=
  (List.range (277/m)).flatMap fun d =>
    (List.range (278-m*(d+1))).map fun a =>
      (List.range (m+1)).map fun j => (a+j*(d+1),pol)

def geom : List Clause := geometry 2 false ++ geometry 16 true

def cell (l : Int) : Nat := 2*(l.natAbs-1)
def required (l : Int) : Bool := decide (l<0)
def bits (xs : List (List Int)) : List Nat := List.range xs.length
def rows (xs : List (List Int)) : List Clause :=
  geom ++ [(bits xs).map (fun i => (278+i,true))] ++
    (bits xs).flatMap fun i => (xs[i]?.getD []).map fun l => [(278+i,false),(cell l,required l)]
def source (xs : List (List Int)) : Std.Sat.CNF Nat := ⟨(rows xs).toArray⟩

def digits (bits n : Nat) : List Nat :=
  let rec read : Nat → Nat → List Nat
    | 0,_ => []
    | k+1,u => u%(2^bits)::read k (u/(2^bits))
  read (n.log2/bits) n

def literal (n : Nat) : Int := if n%2=0 then Int.ofNat (n/2) else -(Int.ofNat (n/2))
def action (line : Nat × Nat) : IntAction :=
  let hints:=(digits 20 line.2).toArray
  if line.1=1 then .addEmpty 0 hints else .addRup 0 ((digits 12 line.1).map literal).toArray hints
def expand (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s b => s ++ b.map action) #[]

end Green17Projected
