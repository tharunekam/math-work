import SingleRawCore

/-! The two outer intervals are unconstrained. Only the central even-length interval is folded. -/
namespace Green17Mirror280.Central
open Green17Mirror280.Single

def label (t n : Nat) : Nat :=
  if 139 ≤ n ∧ n < 278 ∧ t ≤ 277-n then 277-n else n

def original (t : Nat) (blueEnds : Bool) : Std.Sat.CNF Nat :=
  let base := (all279.relabel (label t)).add [(278,true)]
  if blueEnds then (base.add [(276,false)]).add [(277,false)] else base

def centralCase (t : Nat) (blueEnds : Bool) (i : Fin 9) : Std.Sat.CNF Nat :=
  (original t blueEnds).add [(130+i.val,true)]


open Std.Tactic.BVDecide.LRAT

def action10 (line : Nat × Nat) : IntAction :=
  let hints := (digits 20 line.2).toArray
  if line.1=1 then .addEmpty 0 hints else .addRup 0 ((digits 10 line.1).map literal).toArray hints

def expand10 (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s block => s ++ block.map action10) #[]

end Green17Mirror280.Central
