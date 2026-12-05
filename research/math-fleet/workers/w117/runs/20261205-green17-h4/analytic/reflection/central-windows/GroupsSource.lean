import CentralSource

/-! Restrict reflection to an arbitrary specified set of mirror pairs. Every physical index and clause is kept. -/
namespace Green17Mirror280.Groups
open Green17Mirror280.Single

def label (pairs n : Nat) : Nat :=
  if 139≤n ∧ n<278 ∧ pairs.testBit (277-n)=true then 277-n else n

def original (pairs : Nat) (blueEnds : Bool) : Std.Sat.CNF Nat :=
  let base := (all279.relabel (label pairs)).add [(278,true)]
  if blueEnds then (base.add [(276,false)]).add [(277,false)] else base

def condition (base : Std.Sat.CNF Nat) (previous : List Nat) (red : Nat) : Std.Sat.CNF Nat :=
  (previous.foldl (fun (f : Std.Sat.CNF Nat) n=>f.add [(n,false)]) base).add [(red,true)]

def covering (base : Std.Sat.CNF Nat) (previous : List Nat) : List Nat → Prop
  | [] => True
  | i :: more => (condition base previous i).Unsat ∧ covering base (previous++[i]) more

end Green17Mirror280.Groups
