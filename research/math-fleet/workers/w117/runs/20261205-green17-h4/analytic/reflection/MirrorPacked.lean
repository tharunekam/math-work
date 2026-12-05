import ReflectionCase

/-! Packed positive LRAT actions, expanded for Lean's standard verified checker. -/
namespace Green17Bridge.ReflectionCase
open Std.Tactic.BVDecide.LRAT

def digits (bits n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | k+1, u => (u % (2^bits)) :: go k (u / (2^bits))
  go (n.log2/bits) n

def literal (code : Nat) : Int :=
  if code%2=0 then Int.ofNat (code/2) else -(Int.ofNat (code/2))

def action (word : Nat × Nat) : IntAction :=
  let hints := (digits 20 word.2).toArray
  if word.1=1 then .addEmpty 0 hints
  else .addRup 0 ((digits 9 word.1).map literal).toArray hints

def expand (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s block => s ++ block.map action) #[]

end Green17Bridge.ReflectionCase
