import Init

namespace W402.GrowthProgram

structure Board where
  size : Nat
  bits : Nat

def adjacent (board : Board) (x y : Nat) : Bool :=
  board.bits.testBit (22*x+y)

def addEdge (board : Board) (x y : Nat) : Board :=
  ⟨max board.size (y+1), board.bits ||| (2^(22*x+y)) ||| (2^(22*y+x))⟩

def required (x : Nat) : Nat := if x < 2 then 2 else 3

def count (flag : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count flag k + if flag k then 1 else 0

end W402.GrowthProgram

namespace W402.EndpointMasks

def unionMasks (masks : List Nat) : Nat :=
  masks.foldr (fun mask rest => mask ||| rest) 0

end W402.EndpointMasks

namespace W402.EndpointCapacity

def flagCount (allowed : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => flagCount allowed n + if allowed n then 1 else 0

end W402.EndpointCapacity

namespace W402.EndpointCapacity
open W402.EndpointMasks

def visibleDegree (n : Nat) (known : Nat → Nat) (v : Nat) : Nat :=
  flagCount (fun u => (known v).testBit u) n

def highOrMarked (n : Nat) (known : Nat → Nat) (minimal : Bool) (u : Nat) : Bool :=
  decide (u < 2) || (minimal && decide (4 ≤ visibleDegree n known u))

def saturatedAt (n : Nat) (known : Nat → Nat) (minimal : Bool) (v : Nat) : Bool :=
  (decide (v < 2) && decide (2 ≤ visibleDegree n known v)) ||
    (decide (3 ≤ visibleDegree n known v) && (List.range n).any (fun u =>
      (known v).testBit u && highOrMarked n known minimal u))

end W402.EndpointCapacity

namespace W402.GrowthProgram
open W402.EndpointCapacity

def matrixRow (g : Board) (i : Nat) : Nat := g.bits >>> (22*i)

end W402.GrowthProgram

namespace W402.GrowthProgram.NeighborBundles

def bundles : List (List Nat) → Nat → Nat → List (List Nat × Nat)
  | [], capacity, needed =>
      if needed ≤ capacity then [([], needed)] else []
  | group :: groups, capacity, needed =>
      (List.range (min group.length needed + 1)).flatMap fun chosen =>
        (bundles groups capacity (needed - chosen)).map fun pair =>
          (group.take chosen ++ pair.1, pair.2)

def addNamed (board : Board) (pivot : Nat) : List Nat → Board
  | [] => board
  | target :: rest => addNamed (addEdge board pivot target) pivot rest

def addFresh (board : Board) (pivot : Nat) : Nat → Board
  | 0 => board
  | count + 1 => addFresh (addEdge board pivot board.size) pivot count

end W402.GrowthProgram.NeighborBundles

namespace W402.RowClasses
open W402.GrowthProgram

def cluster (key : Nat → Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, head :: tail =>
      (head :: tail.filter (fun i => decide (key i = key head))) ::
        cluster key fuel (tail.filter fun i => !decide (key i = key head))

def rowKey (board : Board) (i : Nat) : Nat :=
  (board.bits >>> (22*i)) &&& (2^22-1)

def groups (board : Board) (labels : List Nat) : List (List Nat) :=
  cluster (rowKey board) labels.length labels

end W402.RowClasses

namespace W402.EndpointMasks

def eraseTarget (targets vertex : Nat) : Nat :=
  if targets.testBit vertex then targets ^^^ 2^vertex else targets

def withoutBits (bits excluded : Nat) : Nat := bits ^^^ (bits &&& excluded)

def scanRow (step : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, targets => targets
  | fuel+1, row, targets =>
    if row = 0 ∨ targets = 0 then targets else
      scanRow step fuel (eraseTarget row row.log2) (step row.log2 targets)

def pruneRows (rows : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, targets => eraseTarget targets v
  | depth+1, v, used, targets =>
    let choices := withoutBits (rows v) used
    if depth = 0 then withoutBits targets choices else
      scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets

def pruneRowCycles (long : Bool) (rows : Nat → Nat) (start targets : Nat) : Nat :=
  let used := 2^start
  let middle := pruneRows rows 7 start used (pruneRows rows 3 start used targets)
  if long then pruneRows rows 15 start used middle else middle

end W402.EndpointMasks

namespace W402.GrowthProgram
open NeighborBundles W402.EndpointCapacity W402.EndpointMasks

def initialLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (List.range board.size).filter fun target =>
    decide (2 ≤ target ∧ target ≠ pivot) && !adjacent board pivot target &&
      !saturatedAt board.size (matrixRow board) minimal target

def initialMask (minimal : Bool) (board : Board) (pivot : Nat) : Nat :=
  unionMasks ((initialLabels minimal board pivot).map fun target => 2^target)

def namedRowBits (board : Board) (u : Nat) : Nat :=
  if u < board.size then (matrixRow board u) &&& (2^board.size-1) else 0

def prunedLabels (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) : List Nat :=
  let remaining := pruneRowCycles long (namedRowBits board)
    pivot (initialMask minimal board pivot)
  (initialLabels minimal board pivot).filter fun target => remaining.testBit target

def pastRows (board : Board) (pivot : Nat) (past : List Nat) (u : Nat) : Nat :=
  let row := namedRowBits board u
  if u = pivot then row &&& unionMasks (past.map fun v => 2^v) else row

def guardNamed (long : Bool) : Board → Nat → List Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, past, target :: rest =>
      (past.isEmpty || (pruneRowCycles long (pastRows board pivot past) pivot (2^target)).testBit target) &&
        guardNamed long (addEdge board pivot target) pivot (target :: past) rest

def guardedChildren (minimal : Bool) (board : Board) (pivot : Nat) (long : Bool := true) : List Board :=
  let groups := RowClasses.groups board (prunedLabels minimal board pivot long)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => guardNamed long board pivot [] pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

def marksReady (board : Board) : Bool :=
  decide (2 ≤ count (adjacent board 0) board.size ∧ 2 ≤ count (adjacent board 1) board.size)

end W402.GrowthProgram

namespace W402.MemoProof

inductive Cache (α : Type) where
  | empty
  | value (item : α)
  | branch (left right : Cache α)

end W402.MemoProof

namespace W402.MemoProof.Cache

def left : Cache α → Cache α
  | .branch l _ => l
  | _ => .empty

def right : Cache α → Cache α
  | .branch _ r => r
  | _ => .empty

def value? : Cache α → Option α
  | .value x => some x
  | _ => none

def get : Nat → Nat → Cache α → Option α
  | 0, _, c => c.value?
  | n+1, k, c => if k % 2 = 0 then get n (k/2) c.left else get n (k/2) c.right

def put : Nat → Nat → α → Cache α → Cache α
  | 0, _, x, _ => .value x
  | n+1, k, x, c => if k % 2 = 0 then .branch (put n (k/2) x c.left) c.right
                      else .branch c.left (put n (k/2) x c.right)

end W402.MemoProof.Cache

namespace W402.MemoProof

structure State (α : Type) where
  position : Nat
  offset : Nat
  cache : Cache α

inductive Action (α witness : Type) where
  | split (children : List α)
  | reuse (source : Nat) (image : witness)

structure Program (α witness : Type) where
  depth : Nat
  retain : Nat → Bool
  decode : α → Nat → Nat → Option (Action α witness × Nat)
  embeds : α → α → witness → Bool

def Program.seal (p : Program α witness) (start : Nat) (x : α) (s : State α) : State α :=
  if p.retain start then {s with cache := Cache.put p.depth start x s.cache} else s

def forest (walk : α → State α → Option (State α)) : List α → State α → Option (State α)
  | [], s => some s
  | head :: rest, s => match walk head s with
    | some next => forest walk rest next
    | none => none

def Program.visit (p : Program α witness) : Nat → α → State α → Option (State α)
  | 0, _, _ => none
  | fuel+1, x, s =>
    match p.decode x s.position s.offset with
    | none => none
    | some (.split children,after) =>
      (forest (p.visit fuel) children ⟨s.position+1,after,s.cache⟩).map (p.seal s.position x)
    | some (.reuse source image,after) =>
      match Cache.get p.depth source s.cache with
      | none => none
      | some old => if p.embeds old x image then some (p.seal s.position x ⟨s.position+1,after,s.cache⟩) else none

def Program.check (program : Program α witness) (fuel : Nat) (root : α)
    (nodes finalOffset : Nat) : Bool :=
  match program.visit fuel root ⟨0, 0, .empty⟩ with
  | none => false
  | some result => decide (result.position = nodes ∧ result.offset = finalOffset)

end W402.MemoProof

namespace W402.PackedMemo

def byte (word : Nat → Nat) (position : Nat) : Nat :=
  (word (position / 1024) >>> (8 * (position % 1024))) &&& 255

def varint (word : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, position =>
      let digit := byte word position
      if digit < 128 then some (digit, position + 1)
      else (varint word fuel (position + 1)).map fun next =>
        (digit % 128 + 128 * next.1, next.2)

def factorial : Nat → Nat
  | 0 => 1
  | count + 1 => (count + 1) * factorial count

def unrank : Nat → List Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, packed => some packed
  | fuel + 1, available, rank, scale, shift, packed =>
      let divisor := scale / (fuel + 1)
      let chosen := rank / divisor
      match available[chosen]? with
      | none => none
      | some vertex =>
          unrank fuel (available.eraseIdx chosen) (rank % divisor) divisor
            (shift + 5) (packed + (vertex <<< shift))

def permutation (size rank : Nat) : Option Nat :=
  let count := size - 2
  unrank count ((List.range count).map (fun vertex => vertex + 2))
    rank (factorial count) 10 32

def image (packed vertex : Nat) : Nat :=
  (packed >>> (5 * vertex)) &&& 31

end W402.PackedMemo

namespace W402.ConcreteMemo
open W402.GrowthProgram W402.MemoProof W402.PackedMemo

def highPair (board : Board) : Bool :=
  let high := (List.range board.size).filter fun vertex =>
    decide (4 ≤ count (adjacent board vertex) board.size)
  high.any fun first => high.any fun second => adjacent board first second

end W402.ConcreteMemo

namespace W402.GrowthProgram
open W402.EndpointMasks W402.RowClasses

def allSetBits (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, row => row == 0
  | fuel + 1, row =>
    if row = 0 then true else
      let vertex := row.log2
      accept vertex && allSetBits accept fuel (eraseTarget row vertex)

def sparseEdges (small large : Board) (image : Nat → Nat) : Bool :=
  (List.range 22).all fun i =>
    allSetBits (fun j => decide (i < small.size ∧ j < small.size) &&
      adjacent large (image i) (image j)) 22 (rowKey small i)

end W402.GrowthProgram

namespace W402.GrowthProgram

def imageBits (image : Nat → Nat) (limit : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 =>
    match imageBits image limit n with
    | none => none
    | some prior =>
      if image n < limit ∧ prior.testBit (image n) = false then
        some (prior ||| 2^(image n))
      else none

def sparseEither (small large : Board) (image : Nat → Nat) : Bool :=
  decide (2 ≤ small.size ∧ small.size ≤ large.size) &&
    (imageBits image large.size small.size).isSome &&
    sparseEdges small large image &&
    decide ((image 0 = 0 ∧ image 1 = 1) ∨ (image 0 = 1 ∧ image 1 = 0))

end W402.GrowthProgram

namespace W402.BlockMemo
open W402.GrowthProgram W402.MemoProof
open W402.ConcreteMemo (highPair)

inductive Advice where
  | expand (pivot : Nat) (long : Bool)
  | high
  | identical (prior : Nat)
  | exterior (prior : Nat) (image : Nat → Nat)
  | localCopy (source : Nat) (image : Nat → Nat)

def action (root : Nat → Board) (index : Nat) (board : Board) :
    Advice → Option (Action Board (Nat → Nat))
  | .expand pivot long =>
    if pivot < board.size ∧ (pivot < 2 ∨ marksReady board = true) then
      some (.split (guardedChildren true board pivot long))
    else none
  | .high => if highPair board then some (.split []) else none
  | .identical prior =>
    if prior < index ∧ board.size = (root prior).size ∧ board.bits = (root prior).bits then
      some (.split [])
    else none
  | .exterior prior image =>
    if prior < index ∧ sparseEither (root prior) board image = true then some (.split []) else none
  | .localCopy source image => some (.reuse source image)

abbrev Reader := Nat → Nat → Nat → Nat → Option (Advice × Nat)

def program (root : Nat → Board) (read : Reader) (retain : Nat → Nat → Bool) (index : Nat) :
    Program Board (Nat → Nat) where
  depth := 12
  retain := retain index
  decode board position offset := do
    let (instruction, after) ← read index position offset board.size
    let step ← action root index board instruction
    return (step, after)
  embeds := sparseEither

end W402.BlockMemo

namespace W402.BlockData
open W402.GrowthProgram W402.PackedMemo W402.BlockMemo W402.ConcreteMemo

structure Bytes where
  instructions : Nat → Nat
  header : Nat → Nat
  shapes : Nat → Nat
  kept : Nat → Nat

def field (words : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field words start n + (byte words (start+n) <<< (8*n))

def headerAt (data : Bytes) (unit : Nat) := field data.header (6*unit) 6

def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 131071

def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 17) &&& 16383

def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 31

def nodes (data : Bytes) (unit : Nat) := cursor data (unit+1) - cursor data unit

def length (data : Bytes) (unit : Nat) := start data (unit+1) - start data unit

def addBits (words : Nat → Nat) (start : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | n+1, bits =>
    let a := byte words (start+2*n)
    let b := byte words (start+2*n+1)
    addBits words start n (bits ||| (1 <<< (22*a+b)) ||| (1 <<< (22*b+a)))

def shapeBits (data : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i =>
    let pos := shape data i
    match varint data.shapes 10 (pos+1) with
    | none => 0
    | some (delta, after) =>
      let old := if delta = 0 then 0 else shapeBits data fuel (i+delta)
      addBits data.shapes (after+1) (byte data.shapes after) old

def root (data : Bytes) (i : Nat) : Board :=
  ⟨byte data.shapes (shape data i), shapeBits data 11 i⟩

def retained (data : Bytes) (unit i : Nat) : Bool :=
  let j := cursor data unit + i
  (byte data.kept (j/8)).testBit (j%8)

def read (data : Bytes) (unit position offset size : Nat) : Option (Advice × Nat) := do
  let base := start data unit
  let atByte := base + offset
  let tag := byte data.instructions atByte
  if tag = 22 then return (.high, offset+1)
  if tag = 23 then
    let (delta, after) ← varint data.instructions 10 (atByte+1)
    return (.identical (unit-delta), after-base)
  if tag = 24 ∨ tag = 25 then
    let (delta, after) ← varint data.instructions 10 (atByte+1)
    let (rank, done) ← varint data.instructions 10 after
    let packed ← permutation size (rank/2)
    let mapped := image (if rank%2=1 then packed-31 else packed)
    if tag = 24 then return (.localCopy (position-delta) mapped, done-base)
    else return (.exterior (unit-delta) mapped, done-base)
  return (.expand (tag%32) (decide (32≤tag)), offset+1)

def stableTest (board : Board) : Bool :=
  decide (board.size ≤ 21 ∧ ∀ i j : Fin 22,
    adjacent board i.val j.val = true → adjacent board j.val i.val = true)

def test (data : Bytes) (i : Nat) : Bool :=
  stableTest (root data i) &&
    (program (root data) (read data) (retained data) i).check
      16 (root data i) (nodes data i) (length data i)

def scan (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count+1 => f start && scan f (start+1) count

end W402.BlockData
