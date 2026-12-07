import Init

namespace W402.LongestPath.Adaptive

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

structure Packet where
  page : Nat → Nat
  opTree : Nat
  oldTree : Nat
  mapTree : Nat
  pathTree : Nat

def Packet.byte (p : Packet) (offset : Nat) : Nat :=
  digit 8 (p.page (offset/512)) (offset%512)

def Packet.bit (p : Packet) (offset : Nat) : Nat :=
  digit 1 (p.byte (offset / 8)) (7 - offset % 8)

def Packet.symbol (p : Packet) (tree : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let branch := digit 8 tree (2*node + p.bit offset)
    if branch < 128 then (branch, offset+1) else p.symbol tree fuel (offset+1) (branch-128)

def Packet.takeBits (p : Packet) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, acc => (acc, offset)
  | count+1, offset, acc => p.takeBits count (offset+1) (2*acc + p.bit offset)

def Packet.natural (p : Packet) (tree offset : Nat) : Nat × Nat :=
  let (width, next) := p.symbol tree 32 offset 0
  let (value, last) := p.takeBits width next 1
  (value-1, last)

def Packet.codes (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, i => ([],i)
  | n+1, i =>
    let (x,j) := p.natural p.pathTree i
    let (xs,k) := p.codes n j
    (x::xs,k)

inductive Step where
  | copy (old image : Nat)
  | pivot (vertex : Nat) (routes : List Nat)
deriving DecidableEq

def Packet.step (p : Packet) (position offset : Nat) : Step × Nat :=
  let (op, j) := p.symbol p.opTree 32 offset 0
  if op = 23 then
    let (rel, k) := p.natural p.oldTree j
    let old := if rel%2 = 0 then rel/2 else position-1-rel/2
    let (image, after) := p.natural p.mapTree k
    (.copy old image, after)
  else if 75 ≤ op then (.pivot (op-75) [0], j)
  else if 50 ≤ op then
    let (count, k) := p.natural p.pathTree j
    let (routes, after) := p.codes count k
    (.pivot (op-50) routes, after)
  else if 26 ≤ op then
    let (route, after) := p.natural p.pathTree j
    (.pivot (op-26) [route], after)
  else (.pivot (op-2) [], j)

end W402.LongestPath.Adaptive
