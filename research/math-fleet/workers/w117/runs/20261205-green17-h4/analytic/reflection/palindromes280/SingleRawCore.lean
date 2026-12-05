import Std.Tactic.BVDecide.LRAT.Checker

/-! Pure source CNF and packed LRAT decoder for the 476 one-mismatch certifying jobs. -/
namespace Green17Mirror280.Single
open Std.Tactic.BVDecide.LRAT

def family279 (m : Nat) (p : Bool) : List (List (Nat × Bool)) :=
  (List.range (278/m)).flatMap fun k =>
    (List.range (279-m*(k+1))).map fun a =>
      (List.range (m+1)).map fun t => (a+t*(k+1),p)

def all279 : Std.Sat.CNF Nat := ⟨(family279 2 false ++ family279 16 true).toArray⟩

def role (h mask : Nat) (left : Bool) (n : Nat) : Nat :=
  if n=278 then 139 else if n=h then (if left then 139 else 140)
  else if n=277-h then (if left then 140 else 139)
  else if mask.testBit ((min n (277-n))) then 140 else (min n (277-n))

def source (h mask : Nat) (left : Bool) : Std.Sat.CNF Nat :=
  ((all279.relabel (role h mask left)).add [(139,true)]).add [(140,false)]

def digits (bits n : Nat) : List Nat :=
  let rec unpack : Nat → Nat → List Nat
    | 0, _ => []
    | k+1, u => (u%(2^bits)) :: unpack k (u/(2^bits))
  unpack (n.log2/bits) n

def literal (n : Nat) : Int := if n%2=0 then Int.ofNat (n/2) else -(Int.ofNat (n/2))

def action (line : Nat × Nat) : IntAction :=
  let hints := (digits 20 line.2).toArray
  if line.1=1 then .addEmpty 0 hints else .addRup 0 ((digits 9 line.1).map literal).toArray hints

def expand (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s block => s ++ block.map action) #[]

end Green17Mirror280.Single
