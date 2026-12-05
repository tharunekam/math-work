import Mathlib

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace W134IndexProfile

inductive ColumnTree where
  | blank
  | leaf (bits : Nat)
  | node (left right : ColumnTree)

def ColumnTree.put (key mask : Nat) : Nat → ColumnTree → ColumnTree
  | 0, .leaf bits => .leaf (bits ||| mask)
  | 0, _ => .leaf mask
  | d+1, t =>
    let (a, b) := match t with
      | .node l r => (l, r)
      | _ => (.blank, .blank)
    if key.testBit d then .node a (put key mask d b)
    else .node (put key mask d a) b

def ColumnTree.get (key : Nat) : Nat → ColumnTree → Nat
  | 0, .leaf bits => bits
  | d+1, .node a b => if key.testBit d then get key d b else get key d a
  | _, _ => 0

def ColumnTree.shift (n : Nat) : ColumnTree → ColumnTree
  | .blank => .blank
  | .leaf bits => .leaf (bits <<< n)
  | .node l r => .node (shift n l) (shift n r)

def ColumnTree.merge : ColumnTree → ColumnTree → ColumnTree
  | .blank, b => b
  | a, .blank => a
  | .leaf a, .leaf b => .leaf (a ||| b)
  | .node a b, .node c d => .node (merge a c) (merge b d)
  | _, _ => .blank

def treeBlock (db : Nat → List Nat) (cols digits depth start length : Nat) : ColumnTree := Id.run do
  let mut tree := ColumnTree.blank
  for i in [:length] do
    let row := db (start + i)
    let mask := (1 : Nat) <<< i
    for lit in row do tree := ColumnTree.put lit mask depth tree
    for k in [:digits] do
      if row.length.testBit k then tree := ColumnTree.put (cols+k) mask depth tree
  return tree.shift start

def treeIndex (db : Nat → List Nat) (cols digits depth : Nat) : Nat → Nat → Nat → ColumnTree
  | 0, start, length => treeBlock db cols digits depth start length
  | fuel+1, start, length =>
    if length ≤ 128 then treeBlock db cols digits depth start length
    else
      let m := length / 2
      (treeIndex db cols digits depth fuel start m).merge
        (treeIndex db cols digits depth fuel (start+m) (length-m))

def arraysIndex (db : Nat → List Nat) (cols digits length : Nat) : Array Nat × Array Nat := Id.run do
  let mut occ := Array.replicate cols 0
  let mut planes := Array.replicate digits 0
  for i in [:length] do
    let bit := (1 : Nat) <<< i
    let row := db i
    for lit in row do occ := occ.modify lit (fun old => old ||| bit)
    for k in [:digits] do
      if row.length.testBit k then planes := planes.modify k (fun old => old ||| bit)
  return (occ, planes)

def decodeRow : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else (x % 2048) :: decodeRow n (x >>> 11)

def signature (n : Nat) (column : Nat → Nat) : Nat :=
  (List.range n).foldl (fun a k => (a * 1000003 + column k) % 1000000007) 0

end W134IndexProfile
