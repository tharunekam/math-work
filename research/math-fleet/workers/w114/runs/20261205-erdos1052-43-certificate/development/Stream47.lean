import MathFleet.W114.CompactPrices
import MathFleet.W114.DegreeCutoff

/-! Decode the Huffman cutoff stream and the sparse integer price exceptions for 43 to 47.
The decoder supplies numerical witnesses to a separate proof checker. -/
namespace MathFleet.W114.Stream47

open MathFleet.W114.ZeroThree

structure Book where
  counts : List ℕ
  symbols : Array ℕ

inductive Bytes where
  | word (value : ℕ)
  | branch (even odd : Bytes)

private def getWord : Bytes → ℕ → ℕ
  | .word n, i => if i=0 then n else 0
  | .branch left right, i =>
    if i%2=0 then getWord left (i/2) else getWord right (i/2)

private def packetByte (s : Bytes) (offset : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (getWord s (offset/512)) (8*(offset%512))) 255

private def bitAt (s : Bytes) (p : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (packetByte s (p/8)) (7-p%8)) 1

structure Packet where
  cut : Bytes
  sparse : Bytes
  sparseBytes : ℕ
  tagBook : Book
  maskBook : Book
  offsetBook : Book

structure Position where
  bit : ℕ
  byte : ℕ
  index : ℕ
  next : ℕ
  deriving DecidableEq

def endIndex : ℕ := 2^128

private def takeBits (s : Bytes) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, atBit, acc => takeBits s n (atBit+1) (2*acc+bitAt s atBit)

private def readSymbol (s : Bytes) (book : Book) (p : ℕ) : ℕ × ℕ :=
  go book.counts p 0 0 0
where
  go : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | [], bit, _, _, _ => (0,bit)
    | count::rest, bit, priorCode, first, start =>
      let code := 2*priorCode + bitAt s bit
      if first ≤ code && code < first+count then
        ((book.symbols[start+code-first]?).getD 0,bit+1)
      else go rest (bit+1) code (2*(first+count)) (start+count)

private def varint (getByte : ℕ → ℕ) (start : ℕ) : ℕ × ℕ :=
  go 32 start 0 1
where
  go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, pos, acc, _ => (acc,pos)
    | fuel+1, pos, acc, power =>
      let v := getByte pos
      let total := acc+power*(v%128)
      if v<128 then (total,pos+1) else go fuel (pos+1) total (128*power)

private def readDeltas (getByte : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, pos => ([],pos)
  | n+1, mask, pos =>
    let (v,p) := if mask%2=1 then varint getByte pos else (0,pos)
    let (xs,q) := readDeltas getByte n (mask/2) p
    (v::xs,q)

private structure Extra where
  mode : ℕ
  horizonCode : ℕ
  literal : Option (List ℕ)

private def extra (packet : Packet) (length : ℕ) (p : Position) : Extra × Position :=
  if p.index ≠ p.next then (⟨0,0,none⟩,{ p with index := p.index+1 })
  else
    let read := packetByte packet.sparse
    let (op,i) := varint read p.byte
    let (v,j) := if op%4=3 then
      let (mask,j) := varint read i
      let (ds,k) := readDeltas read length mask j
      (some ds,k)
    else (none,i)
    let (next,k) := if j≥packet.sparseBytes then (endIndex,j)
      else
        let (distance,k) := varint read j
        (p.next+1+distance,k)
    (⟨op%4, op/4, v⟩, ⟨p.bit,k,p.index+1,next⟩)

private def maskProd : List ℕ → ℕ → ℕ
  | [], _ => 1
  | f::fs, mask => (if mask%2=1 then f else 1) * maskProd fs (mask/2)

private def decodeZ (p : Packet) (b c prior H twice gap : ℕ) (xs : List ℕ) (bit : ℕ) :
    ℕ × ℕ :=
  let (tag,i) := readSymbol p.cut p.tagBook bit
  if p.maskBook.counts.isEmpty then
    if tag=0 then (b+1,i) else if tag=1 then (H,i) else if tag=2 then (prior,i)
    else (cutoffAfter b c H (tag-2) xs,i)
  else if tag=0 then (b+1,i)
  else if tag=1 then (H,i)
  else if tag=2 then (prior,i)
  else if tag=3 then
    let (mask,j) := readSymbol p.cut p.maskBook i
    let (offset,k) := readSymbol p.cut p.offsetBook j
    let width := if c=0 then 0 else c.log2+1
    let threes := takeBits p.cut width k 0
    let factor := 3^threes * maskProd (xs.mergeSort Nat.ble) mask
    let center := (ceilQuot twice (gap*factor)).log2+1
    let power := if offset%2=1 then center-(offset+1)/2 else center+offset/2
    (factor*2^power,k+width)
  else
    let (z,n) := varint (fun j => takeBits p.cut 8 (i+8*j) 0) 0
    (z,i+8*n)

private def lookupPrice (f fallback : ℕ) : List ℕ → List ℕ → ℕ
  | x::xs, a::as => if f=x then a else lookupPrice f fallback xs as
  | _, _ => fallback

structure Charges where
  cutoff : ℕ
  horizon : ℕ
  exponent : ℕ
  denominator : ℕ
  rate : ℕ
  numerators : List ℕ

def exponent (z : ℕ) : ℕ :=
  if z ≤ 127 then 7 else if z ≤ 8191 then 13 else if z ≤ 131071 then 17
  else if z ≤ 524287 then 19 else if z ≤ 2147483647 then 31
  else if z ≤ 2305843009213693951 then 61 else 89

/-- Decode one nonterminal row. Positive-three greedy prices are supplied by the caller. -/
def rowWith (positive : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × List ℕ)
    (packet : Packet) (_l b c D : ℕ) (xs : List ℕ) (parentZ : ℕ) (pos : Position) :
    Charges × Position :=
  let twice := 2*3^(c+1)*xs.prod
  let gap := twice-D
  let (x,r) := extra packet (xs.length+(if c=0 then 0 else 1)) pos
  let h0 := max 1024 (max (4*(b+1)) (ceilQuot (128*(xs.length+c+1)*twice) gap))
  let H := h0 * (if x.horizonCode=0 then 1 else if x.horizonCode=1 then 16 else 256)
  let scale := 2^(24+(ceilQuot twice gap).log2)
  let (z,afterBit) := decodeZ packet b c parentZ H twice gap xs r.bit
  let floor := ceilQuot (2*scale) (H-1)
  let (rate,a) := match x.literal with
    | some ds =>
      let allPrices := ds.map (fun d => floor+d)
      let (rate,cs) := if c=0 then (floor,allPrices) else (allPrices.headD floor,allPrices.drop 1)
      let order := xs.mergeSort Nat.ble
      (rate,xs.map fun f => lookupPrice f floor order cs)
    | none =>
      let mode := if x.mode=0 then 0 else if x.mode=1 then 3 else 2
      if c=0 then (floor,recoverPrices xs z H scale mode) else positive xs c z H scale mode
  (⟨z,H,exponent z,scale,rate,a⟩,{r with bit := afterBit})

end MathFleet.W114.Stream47
