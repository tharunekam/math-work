module
prelude
public import Init.Data.List.Basic
public import Init.Data.List.Range
public import Init.Data.Nat.Bitwise.Basic
public import Init.Tactics
@[expose] public section
namespace Erdos132.SparseFourOld

structure PaletteTable where
  spokes : List Nat
  rows : List Nat
  upperNeighbours : List Nat

def atMostThree (v : Nat) : Bool :=
  let a := v &&& (v-1)
  let b := a &&& (a-1)
  (b &&& (b-1)) == 0

def distanceBit (row c : Nat) : Nat :=
  let tag := (row >>> (6*c)) &&& 63
  if tag == 0 then 0 else 1 <<< (tag-1)

def atIndex : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::xs, n+1 => atIndex xs n

def extend (t : PaletteTable) (v : Nat) (chosen : List Nat) (c : Nat) : Nat :=
  chosen.foldl (fun m i => m ||| distanceBit (atIndex t.rows i) c) (v ||| atIndex t.spokes c)

def compatible (t : PaletteTable) : Nat → List Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | k+1, available, mask, chosen => available.any (fun c =>
      let h := extend t mask chosen c
      let adjacent := atIndex t.upperNeighbours c
      atMostThree h && compatible t k (available.filter (fun j => ((adjacent >>> j) &&& 1) == 1)) h (c::chosen))

end Erdos132.SparseFourOld
