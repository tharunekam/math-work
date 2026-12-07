import BlockMemo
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

theorem stable_of_test {board : Board} (checked : stableTest board = true) : Stable board := by
  have cert : board.size ≤ 21 ∧ ∀ i j : Fin 22, adjacent board i.val j.val = true →
      adjacent board j.val i.val = true := of_decide_eq_true checked
  exact ⟨cert.1, fun i j hi hj edge => cert.2 ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

def test (data : Bytes) (i : Nat) : Bool :=
  stableTest (root data i) &&
    (program (root data) (read data) (retained data) i).check
      16 (root data i) (nodes data i) (length data i)

def scan (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count+1 => f start && scan f (start+1) count

def Covered (f : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → f i = true

theorem scan_sound (f : Nat → Bool) (start count : Nat) (ok : scan f start count = true) :
    Covered f start (start+count) := by
  induction count generalizing start with
  | zero =>
    intro i lower upper
    omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp ok
    intro i lower upper
    by_cases same : i = start
    · simpa only [same] using both.1
    · exact ih (start+1) both.2 i (by omega) (by omega)

theorem join {f : Nat → Bool} {start middle stop : Nat}
    (left : Covered f start middle) (right : Covered f middle stop) : Covered f start stop := by
  intro i lower upper
  by_cases side : i < middle
  · exact left i lower side
  · exact right i (by omega) upper

end W402.BlockData
