import Pure280

namespace Green17Mirror280
open Std.Tactic.BVDecide.LRAT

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

end Green17Mirror280
