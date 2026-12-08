import Std

namespace PentominoShallow

abbrev Tile := Nat × Nat × Nat

def tile (i a b : Nat) : Tile :=
  let h := 2^(i+2*a)
  let v := 7 <<< i
  if b=0 then (v,h,h) else (h,h,v)

def tiles : List Tile :=
  (List.range 5).flatMap fun i => (List.range 2).flatMap fun a =>
    (List.range 2).map fun b => tile i a b

def optional := tiles.filter fun t => (t.1 &&& 31) == 0

def free (a b c : Nat) (t : Tile) :=
  (a &&& t.1 == 0) && (b &&& t.2.1 == 0) && (c &&& t.2.2 == 0)

def finish : List Tile → Nat → Nat → Nat → List Nat
  | [], _, b, c => [128*b+c]
  | t::rest,a,b,c => finish rest a b c ++
      (if free a b c t then
        finish rest (a ||| t.1) (b ||| t.2.1) (c ||| t.2.2) else [])

def fill : Nat → Nat → Nat → Nat → List Nat
  | 0,a,b,c => if a &&& 31 = 31 then finish optional a b c else []
  | fuel+1,a,b,c =>
    match (List.range 5).find? (fun y => !(a.testBit y)) with
    | none => finish optional a b c
    | some y =>
      (tiles.filter fun t => t.1.testBit y && free a b c t).flatMap fun t =>
        fill fuel (a ||| t.1) (b ||| t.2.1) (c ||| t.2.2)

def next (state : List Nat) (holes : Nat) : List Nat :=
  let out := state.flatMap fun k =>
    if (k/128) &&& holes = 0 then fill 5 (k/128 ||| holes) (k%128) 0 else []
  (out.mergeSort (fun a b => decide (a ≤ b))).eraseDups

def pattern : Nat → List (Nat × Nat)
  | 0 => [(0,0),(0,2)]
  | 1 => [(0,0),(2,0)]
  | 2 => [(0,3),(3,2)]
  | _ => [(3,0),(2,3)]

def holesAt (p x : Nat) := ((pattern p).filter (fun z => z.1 == x)).foldl
  (fun acc z => acc ||| (1 <<< z.2)) 0

def prefix (p : Nat) : Nat → List Nat
  | 0 => [0]
  | i+1 => next (prefix p i) (holesAt p i)

def joins (left right : List Nat) : Bool :=
  left.any fun v =>
    let a := v/128
    let b := v%128
    (List.range 4).any fun i => (List.range 4).any fun j =>
      let rx := (31 ^^^ (b &&& 31)) ||| (i <<< 5)
      let ry := (31 ^^^ (a &&& 31)) ||| (j <<< 5)
      (b &&& rx == 0) && (a &&& ry == 0) && right.contains (rx*128+ry)

end PentominoShallow
