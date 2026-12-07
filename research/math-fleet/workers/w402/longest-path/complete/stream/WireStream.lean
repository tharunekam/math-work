import Init

namespace W402.LongestPath.Stream

def digit (width word index : Nat) : Nat := (word >>> (width * index)) % 2^width

def armorWord (page : String) (index : Nat) : Nat :=
  let bytes := page.toUTF8
  let pick := fun j : Nat =>
    let c := (bytes[5 * index + j]?.getD 0).toNat
    c - 33 - (if 34 < c then 1 else 0) - (if 92 < c then 1 else 0)
  (((pick 0 * 85 + pick 1) * 85 + pick 2) * 85 + pick 3) * 85 + pick 4

structure Packet where
  page : Nat → String
  bankStart : Nat
  directory : Nat
  opcodeTree : Nat
  sourceTree : Nat
  imageTree : Nat
  pathTree : Nat

def Packet.byte (p : Packet) (offset : Nat) : Nat :=
  let w := offset / 4
  digit 8 (armorWord (p.page (w / 256)) (w % 256)) (3 - offset % 4)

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

def Packet.field (p : Packet) : Nat → Nat → Nat × Nat
  | 0, offset => (0, offset)
  | fuel+1, offset =>
    let b := p.byte offset
    if b < 128 then (b, offset+1) else
      let (rest, next) := p.field fuel (offset+1)
      (b%128 + 128*rest, next)

def Packet.skipRows (p : Packet) : Nat → Nat → Nat
  | 0, offset => offset
  | count+1, offset =>
    let (header, next) := p.field 16 offset
    p.skipRows count (next + (if header%2 = 1 then 2 else 0))

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

private def unrank : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, pool, rank =>
    let f := factorial k
    let i := rank/f
    (pool[i]?.getD 0) :: unrank k (pool.eraseIdx i) (rank%f)

private def intervalStart (n : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => intervalStart n h + (if h = 0 then 0 else choose (n-1) (h-1) * factorial h * 2^h)

private def starts (n : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, later => 0 :: later
  | j+1, rank, later =>
    let last := (List.range (n-1)).foldl (fun best x => if choose x (j+1) ≤ rank then x else best) 0
    starts n j (rank - choose last (j+1)) ((last+1) :: later)

private def intervals (n rank : Nat) : List Nat :=
  let k := (List.range n).foldl (fun best j => if intervalStart n (j+1) ≤ rank then j+1 else best) 1
  let relative := rank - intervalStart n k
  let signs := relative % 2^k
  let middle := relative / 2^k
  let boundaries := starts n (k-1) (middle / factorial k) []
  let sequence := unrank k (List.range k) (middle % factorial k)
  (List.range k).flatMap fun j =>
    let block := sequence[j]?.getD 0
    let a := boundaries[block]?.getD 0
    let b := boundaries[block+1]?.getD n
    let forward := (List.range (b-a)).map (fun i => a+i)
    if signs.testBit j then forward.reverse else forward

def Packet.row (p : Packet) (order id : Nat) : Nat :=
  let slot := p.directory + 2*(id/16)
  let start := p.bankStart + 256*p.byte slot + p.byte (slot+1)
  let offset := p.skipRows (id%16) start
  let (header, next) := p.field 16 offset
  let extra := header%2 = 1
  let size := if extra then p.byte next else order
  let arity := if extra then p.byte (next+1) else order
  let rank := header/2
  let vector := if rank%2 = 1 then unrank size (List.range size) (rank/2) else intervals size (rank/2)
  (vector.take arity).foldr (fun a acc => a + 32*acc) 0

def Packet.pathIds (p : Packet) : Nat → Nat → List Nat × Nat
  | 0, offset => ([], offset)
  | count+1, offset =>
    let (id, next) := p.natural p.pathTree offset
    let (ids, last) := p.pathIds count next
    (id :: ids, last)

inductive Step where
  | pivot (vertex : Nat) (paths : List Nat)
  | copy (earlier image : Nat)
deriving DecidableEq

def Packet.step (p : Packet) (position offset : Nat) : Step × Nat :=
  let (op, next) := p.symbol p.opcodeTree 32 offset 0
  if op = 23 then
    let (relative, arg) := p.natural p.sourceTree next
    let old := if relative%2 = 0 then relative/2 else position-1-relative/2
    let (image, last) := p.natural p.imageTree arg
    (.copy old image, last)
  else
    let u := if 50 ≤ op then op-50 else if 26 ≤ op then op-26 else op-2
    let (count, arg) := if 50 ≤ op then p.natural p.pathTree next else (if 26 ≤ op then 1 else 0, next)
    let (paths, last) := p.pathIds count arg
    (.pivot u paths, last)

end W402.LongestPath.Stream
