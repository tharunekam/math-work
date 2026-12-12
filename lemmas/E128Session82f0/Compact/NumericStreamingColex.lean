import E128Session82f0.Compact.Tree
import E128Session82f0.Compact.Reconstruct

/-
Session sess-20261211-2255-82f0. Ordinary pure data decoding for the attributed
W9061604/W160/W17/@AmfixXx/@sanchan donor certificate. Parsing and reconstruction
are not proof oracles: the resulting ProofTree must separately pass CheckTree.
Malformed input returns a zero-denominator empty leaf, which CheckLeaf rejects.
No custom syntax, elaborator, native decision, or unchecked theorem is used.
Separate streaming-reader draft; strict compilation and kernel replay are pending.
-/

set_option autoImplicit false

namespace E128Session82f0.Compact.NumericStreamingColex

structure Reader where
  blocks : List ℕ
  value : ℕ := 0
  blockBytes : ℕ := 0
  byte : ℕ := 0
  byteBits : ℕ := 0
  pos : ℕ := 0
  limit : ℕ
  valid : Bool := true

/-- Retain only one partially consumed block and byte. No frame-sized array is
constructed or indexed. Numeric blocks have exactly 4096 little-endian bytes. -/
def refill (r : Reader) : Reader :=
  if 0 < r.byteBits then r
  else if 0 < r.blockBytes then
    { r with value := r.value / 256, blockBytes := r.blockBytes - 1
             byte := r.value % 256, byteBits := 8 }
  else
    match r.blocks with
    | [] => { r with valid := false }
    | block :: rest =>
        { r with blocks := rest, value := block / 256, blockBytes := 4095
                 byte := block % 256, byteBits := 8 }

def readBit (r : Reader) : ℕ × Reader :=
  if r.valid && decide (r.pos < r.limit) then
    let next := refill r
    if next.valid then
      (next.byte % 2,
        { next with byte := next.byte / 2, byteBits := next.byteBits - 1
                    pos := next.pos + 1 })
    else (0, next)
  else (0, { r with valid := false })

def bitsAux (count : ℕ) (input : Reader) : ℕ × Reader := Id.run do
  let mut value := 0
  let mut r := input
  for i in [0:count] do
    let (b, next) := readBit r
    value := value + b * 2^i
    r := next
  return (value, r)

def bits (count : ℕ) : StateM Reader ℕ := fun r => bitsAux count r

def unaryAux : ℕ → Reader → ℕ × Reader
  | 0, r => (0, { r with valid := false })
  | fuel + 1, r =>
      let (b, next) := readBit r
      if !next.valid then (0, next)
      else if b = 1 then (0, next)
      else let (q, last) := unaryAux fuel next; (q + 1, last)

def rice (k : ℕ) : StateM Reader ℕ := fun r =>
  let (q, next) := unaryAux (r.limit - r.pos + 1) r
  let (low, last) := bitsAux k next
  (q * 2^k + low, last)

def align : StateM Reader Unit := do
  let r ← get
  let (_, next) := bitsAux ((8 - r.pos % 8) % 8) r
  set next

def invalidate : StateM Reader Unit := modify fun r => { r with valid := false }

def signed (n : ℕ) : ℤ :=
  if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat (n / 2) - 1

structure Codebook where
  counts : Array ℕ := #[]
  first : Array ℕ := #[]
  offsets : Array ℕ := #[]
  symbols : Array ℕ := #[]
  maxLength : ℕ := 0
  valid : Bool := true

def makeCodebook (lengths : Array ℕ) : Codebook := Id.run do
  let maximum := lengths.foldl max 0
  let mut counts := Array.replicate (maximum + 1) 0
  for length in lengths do
    if 0 < length then
      counts := counts.mapIdx fun i n => if i = length then n + 1 else n
  let mut first : Array ℕ := #[]
  let mut offsets : Array ℕ := #[]
  let mut symbols : Array ℕ := #[]
  let mut code := 0
  let mut offset := 0
  let mut good := true
  for length in [0:maximum + 1] do
    if 0 < length then code := 2 * (code + (counts[length - 1]?.getD 0))
    first := first.push code
    offsets := offsets.push offset
    offset := offset + (counts[length]?.getD 0)
    good := good && decide (code + (counts[length]?.getD 0) ≤ 2^length)
  for length in [1:maximum + 1] do
    for i in [0:lengths.size] do
      if lengths[i]?.getD 0 = length then symbols := symbols.push i
  return { counts := counts, first := first, offsets := offsets, symbols := symbols
           maxLength := maximum, valid := good }

def readCodebook (count width : ℕ) : StateM Reader Codebook := do
  let mut lengths : Array ℕ := #[]
  for _ in [0:count] do
    let length ← bits width
    lengths := lengths.push length
  let result := makeCodebook lengths
  if !result.valid then invalidate
  return result

def huffmanAux : ℕ → ℕ → ℕ → Codebook → StateM Reader ℕ
  | 0, _, _, _ => do invalidate; return 0
  | fuel + 1, length, codeSoFar, table => do
      let b ← bits 1
      let code := 2 * codeSoFar + b
      let nextLength := length + 1
      let first := table.first[nextLength]?.getD 0
      let count := table.counts[nextLength]?.getD 0
      if first ≤ code ∧ code < first + count then
        return table.symbols[(table.offsets[nextLength]?.getD 0) + code - first]?.getD 0
      else huffmanAux fuel nextLength code table

def huffman (table : Codebook) : StateM Reader ℕ :=
  huffmanAux table.maxLength 0 0 table

/-- Small finite binomial computation used only to decode a subset of 91 bits.
Correctness of this computation is not a premise of certificate soundness. -/
def chooseSmall (n k : ℕ) : ℕ := Id.run do
  if n < k then return 0
  let mut value := 1
  for i in [0:k] do
    value := value * (n - k + i + 1) / (i + 1)
  return value

def width91 (n : ℕ) : ℕ := Id.run do
  let mut width := 0
  for i in [0:92] do
    if 2^i ≤ n then width := i + 1
  return width

/-- Descending colex unranking needs one binomial computation and at most
91 recurrence steps. The reconstructed leaf still has to pass CheckLeaf. -/
def unrankMask (count rank : ℕ) : ℕ := Id.run do
  let mut remaining := rank
  let mut needed := count
  let mut capacity := chooseSmall 91 count
  let mut mask := 0
  for step in [0:91] do
    if 0 < needed then
      let n := 91 - step
      let below := capacity * (n - needed) / n
      if remaining < below then
        capacity := below
      else
        mask := mask + 2^(n - 1)
        remaining := remaining - below
        capacity := capacity * needed / n
        needed := needed - 1
  return mask

structure RawDual where
  den : ℕ := 0
  terms : Array (ℕ × ℤ) := #[]
  deriving Inhabited

structure RawLeaf where
  products : Array (ℕ × ℕ) := #[]
  halves : Array ℕ := #[]
  squares : Array (Array ℤ) := #[]
  zeroMask : ℕ := 0
  deriving Inhabited

inductive RawTree where
  | leaf (index : ℕ)
  | split (mask : ℕ) (ge le : RawTree)
  deriving Inhabited

structure Packet where
  duals : Array RawDual := #[]
  maskPivots : Array (ℕ × ℕ) := #[]
  halfDescriptors : Array (ℕ × ℕ × ℕ) := #[]
  tree : RawTree := .leaf 0
  leaves : Array RawLeaf := #[]
  valid : Bool := false
  deriving Inhabited

def readRawTree : ℕ → Array ℕ → ℕ → ℕ → StateM Reader (RawTree × ℕ)
  | 0, _, _, next => do
      invalidate
      return (.leaf next, next + 1)
  | fuel + 1, masks, width, next => do
      let tag ← bits 1
      if tag = 0 then return (.leaf next, next + 1)
      else
        let i ← bits width
        if masks.size ≤ i then invalidate
        let (ge, middle) ← readRawTree fuel masks width next
        let (le, last) ← readRawTree fuel masks width middle
        return (.split (masks[i]?.getD 0) ge le, last)

def leafDepths : RawTree → ℕ → List ℕ
  | .leaf _, depth => [depth]
  | .split _ ge le, depth => leafDepths ge (depth + 1) ++ leafDepths le (depth + 1)

def triangleAux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _ => (0, 0)
  | fuel + 1, size, row, rank =>
      if rank < size - row then (row, row + rank)
      else triangleAux fuel size (row + 1) (rank - (size - row))

/-- The frame contains separate byte-aligned sections, in the exact order
used by the canonical Python encoder. No real-valued quantity is parsed. -/
def readPacket : StateM Reader Packet := do
  let dualCount ← bits 16
  let maskPivotCount ← bits 16
  let halfDescriptorCount ← bits 16
  let splitCount ← bits 16
  let nodeCount ← bits 16
  let leafCount ← bits 16
  let kd ← bits 3
  let kt ← bits 3
  let ki ← bits 3
  let kc ← bits 3
  let dualWidth ← bits 4
  let maskPivotWidth ← bits 4
  let halfWidth ← bits 4
  let splitWidth ← bits 4
  let productCountWidth ← bits 4
  let halfCountWidth ← bits 4
  let squareCountWidth ← bits 4
  let maxProductSymbol ← bits 16
  align
  let productCodebook ← readCodebook (maxProductSymbol + 1) 5
  align
  let squareCodebook ← readCodebook 17 3
  align
  let mut duals : Array RawDual := #[]
  for _ in [0:dualCount] do
    let denominator ← rice kd
    let terms ← rice kt
    let mut row := 0
    let mut entries : Array (ℕ × ℤ) := #[]
    for _ in [0:terms + 1] do
      let delta ← rice ki
      row := row + delta
      let value ← rice kc
      entries := entries.push (row, signed value)
    duals := duals.push { den := denominator + 1, terms := entries }
  align
  let mut maskPivots : Array (ℕ × ℕ) := #[]
  for _ in [0:maskPivotCount] do
    let mask ← bits 13
    let pivot ← bits 4
    if 13 ≤ pivot then invalidate
    maskPivots := maskPivots.push (mask, pivot)
  align
  let mut halfDescriptors : Array (ℕ × ℕ × ℕ) := #[]
  for _ in [0:halfDescriptorCount] do
    let maskPivot ← bits maskPivotWidth
    let lo ← bits dualWidth
    let hi ← bits dualWidth
    if maskPivotCount ≤ maskPivot ∨ dualCount ≤ lo ∨ dualCount ≤ hi then invalidate
    halfDescriptors := halfDescriptors.push (maskPivot, lo, hi)
  align
  let mut splitMasks : Array ℕ := #[]
  for _ in [0:splitCount] do
    let mask ← bits 13
    splitMasks := splitMasks.push mask
  align
  let (tree, actualLeafCount) ← readRawTree 64 splitMasks splitWidth 0
  if actualLeafCount ≠ leafCount ∨ nodeCount ≠ 2 * leafCount - 1 then invalidate
  align
  let depths := (leafDepths tree 0).toArray
  if depths.size ≠ leafCount then invalidate
  let mut counts : Array (ℕ × ℕ × ℕ) := #[]
  for _ in [0:leafCount] do
    let np ← bits productCountWidth
    let nh ← bits halfCountWidth
    let ns ← bits squareCountWidth
    counts := counts.push (np, nh, ns)
  align
  let mut productLists : Array (Array (ℕ × ℕ)) := #[]
  for index in [0:leafCount] do
    let (np, _, _) := counts[index]?.getD (0, 0, 0)
    let size := 34 + (depths[index]?.getD 0)
    let mut rank := 0
    let mut products : Array (ℕ × ℕ) := #[]
    for _ in [0:np] do
      let delta ← huffman productCodebook
      rank := rank + delta
      if size * (size + 1) / 2 ≤ rank then invalidate
      products := products.push (triangleAux (size + 1) size 0 rank)
    productLists := productLists.push products
  align
  let mut halfLists : Array (Array ℕ) := #[]
  let mut nextHalf := 0
  for index in [0:leafCount] do
    let (_, nh, _) := counts[index]?.getD (0, 0, 0)
    let mode ← bits 4
    if 14 < mode then invalidate
    let mut halves : Array ℕ := #[]
    for _ in [0:nh] do
      let tag ← bits 1
      let mut h := nextHalf
      if tag = 0 then nextHalf := nextHalf + 1
      else
        let distance ← if mode = 14 then bits halfWidth else rice mode
        if nextHalf ≤ distance then invalidate
        h := nextHalf - 1 - distance
      if halfDescriptorCount ≤ h then invalidate
      halves := halves.push h
    halfLists := halfLists.push halves
  if nextHalf ≠ halfDescriptorCount then invalidate
  align
  let mut squareLists : Array (Array (Array ℤ)) := #[]
  for index in [0:leafCount] do
    let (_, _, ns) := counts[index]?.getD (0, 0, 0)
    let mut squares : Array (Array ℤ) := #[]
    for _ in [0:ns] do
      let mut normal : Array ℤ := #[]
      for _ in [0:13] do
        let raw ← huffman squareCodebook
        if 16 < raw then invalidate
        normal := normal.push (signed raw)
      squares := squares.push normal
    squareLists := squareLists.push squares
  align
  let mut leaves : Array RawLeaf := #[]
  for index in [0:leafCount] do
    let complement ← bits 1
    let count ← bits 6
    let capacity := chooseSmall 91 count
    let rank ← bits (width91 (capacity - 1))
    if 45 < count ∨ capacity ≤ rank then invalidate
    let small := unrankMask count rank
    let zeroMask := if complement = 1 then 2^91 - 1 - small else small
    leaves := leaves.push
      { products := productLists[index]?.getD #[]
        halves := halfLists[index]?.getD #[]
        squares := squareLists[index]?.getD #[]
        zeroMask := zeroMask }
  align
  let r ← get
  return
    { duals := duals, maskPivots := maskPivots, halfDescriptors := halfDescriptors
      tree := tree, leaves := leaves, valid := r.valid && decide (r.pos = r.limit) }

/-- E12N magic and a little-endian body length are consumed by the same
streaming reader. Explicit length retains high zero bytes of the final block. -/
def decodePacket (length : ℕ) (blocks : Array ℕ) : Packet :=
  let reader : Reader := { blocks := blocks.toList, limit := length * 8 }
  let (magic, next) := bitsAux 32 reader
  let (bodySize, ready) := bitsAux 32 next
  let frameGood := ready.valid && decide (8 ≤ length ∧ bodySize + 8 = length) &&
    (magic == 0x4e323145)
  (readPacket { ready with valid := frameGood }).1

def emptyLeaf (r : ℕ) : Leaf r where
  den := 0
  productCount := 0
  products := fun t => Fin.elim0 t
  squareCount := 0
  squares := fun t => Fin.elim0 t
  halfCount := 0
  halves := fun t => Fin.elim0 t

def dualFromRaw (r : ℕ) (raw : RawDual) : Dual r :=
  let massCoeff := raw.terms.foldl (fun total term => if term.1 = 0 then total + term.2 else total) 0
  let terms := raw.terms.filter (fun term => term.1 != 0)
  if hr : 0 < r then
    { den := raw.den
      massCoeff := massCoeff
      terms := terms.size
      row := fun t => ⟨((terms[t.val]?.getD (0, 0)).1 - 1) % r, Nat.mod_lt _ hr⟩
      coeff := fun t => (terms[t.val]?.getD (0, 0)).2.toNat }
  else
    { den := 0, massCoeff := massCoeff, terms := 0
      row := fun t => Fin.elim0 t, coeff := fun t => Fin.elim0 t }

def templateLeaf (r : ℕ) (packet : Packet) (raw : RawLeaf) : Leaf r where
  den := 0
  productCount := raw.products.size
  products t :=
    let (i, j) := raw.products[t.val]?.getD (0, 0)
    { left := ⟨i % (13 + r), Nat.mod_lt _ (by omega)⟩
      right := ⟨j % (13 + r), Nat.mod_lt _ (by omega)⟩
      weight := 0 }
  squareCount := raw.squares.size
  squares t :=
    let normal := raw.squares[t.val]?.getD #[]
    { normal := fun i => normal[i.val]?.getD 0, weight := 0 }
  halfCount := raw.halves.size
  halves t :=
    let index := raw.halves[t.val]?.getD 0
    let (mp, lo, hi) := packet.halfDescriptors[index]?.getD (0, 0, 0)
    let (mask, pivot) := packet.maskPivots[mp]?.getD (0, 0)
    { half := { mask := mask, pivot := ⟨pivot % 13, Nat.mod_lt _ (by decide)⟩ }
      weight := 0
      low := dualFromRaw r (packet.duals[lo]?.getD default)
      high := dualFromRaw r (packet.duals[hi]?.getD default) }

def maskNormal (mask : ℕ) : IVec := fun i => if mask.testBit i.val then 1 else 0

/-- Reconstruction receives exactly the system accumulated along this signed
path. Squares do not enter that system. The result still requires CheckTree. -/
def instantiateTree {r : ℕ} (s : LinearSystem r) (g : Graph) (packet : Packet)
    (tree : RawTree) : ProofTree r :=
  match tree with
  | .leaf index =>
      let raw := packet.leaves[index]?.getD default
      .leaf (reconstructedLeaf s g (templateLeaf r packet raw) raw.zeroMask)
  | .split mask ge le =>
      let normal := maskNormal mask
      .split normal 20
        (instantiateTree (s.append normal 20) g packet ge)
        (instantiateTree (s.append (fun i => -normal i) (-20)) g packet le)

def decodeTree (s : LinearSystem 21) (g : Graph) (length : ℕ) (blocks : Array ℕ) : ProofTree 21 :=
  let packet := decodePacket length blocks
  if packet.valid then instantiateTree s g packet packet.tree else .leaf (emptyLeaf 21)

end E128Session82f0.Compact.NumericStreamingColex
