import BlockMemo
namespace W402.BlockData
open W402.GrowthProgram W402.PackedMemo W402.BlockMemo W402.ConcreteMemo

structure Bytes where
  instructions : Nat → Nat
  header : Nat → Nat
  shapes : Nat → Nat
  kept : Nat → Nat
  tags : Nat → Nat
  entries : Nat → Nat
  first : Nat → Nat
  middle : Nat → Nat
  last : Nat → Nat

def field (words : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => field words start n + (byte words (start+n) <<< (8*n))

def headerAt (data : Bytes) (unit : Nat) := field data.header (6*unit) 6
def start (data : Bytes) (unit : Nat) := (headerAt data unit) &&& 131071
def shape (data : Bytes) (unit : Nat) := ((headerAt data unit) >>> 17) &&& 16383
def cursor (data : Bytes) (unit : Nat) := (headerAt data unit) >>> 31
def nodes (data : Bytes) (unit : Nat) := cursor data (unit+1) - cursor data unit
def length (data : Bytes) (unit : Nat) := start data (unit+1) - start data unit

def pairBits (old a b : Nat) : Nat :=
  (addEdge ⟨0, old⟩ (a % 22) (b % 22)).bits

def SymmetricBits (bits : Nat) : Prop := Symmetric ⟨0, bits⟩

theorem pair_symmetric {old : Nat} (symmetric : SymmetricBits old) (a b : Nat) :
    SymmetricBits (pairBits old a b) :=
  addEdge_symmetric (board := ⟨0, old⟩) (x := a % 22) (y := b % 22) symmetric
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def addWords (words : Nat → Nat) (base : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | n+1, bits => addWords words base n
      (pairBits bits (byte words (base+2*n)) (byte words (base+2*n+1)))

theorem words_symmetric (words : Nat → Nat) (base n bits : Nat)
    (valid : SymmetricBits bits) : SymmetricBits (addWords words base n bits) := by
  induction n generalizing bits with
  | zero => exact valid
  | succ n ih => exact ih _ (pair_symmetric valid _ _)

theorem empty_symmetric : SymmetricBits 0 := by
  intro i j _ _ present
  simp [adjacent] at present

def dictionary (data : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i =>
    let offset := shape data i
    match varint data.shapes 10 (offset+1) with
    | none => 0
    | some (distance, after) =>
      let base := if distance=0 then 0 else dictionary data fuel (i+distance)
      addWords data.shapes (after+1) (byte data.shapes after) base

theorem dictionary_symmetric (data : Bytes) (fuel i : Nat) : SymmetricBits (dictionary data fuel i) := by
  induction fuel generalizing i with
  | zero => exact empty_symmetric
  | succ fuel ih =>
    cases entry : varint data.shapes 10 (shape data i + 1) with
    | none => simpa only [dictionary, entry] using empty_symmetric
    | some pair =>
      obtain ⟨distance, after⟩ := pair
      simp only [dictionary, entry]
      apply words_symmetric
      by_cases zero : distance=0
      · simpa only [if_pos zero] using empty_symmetric
      · simpa only [if_neg zero] using ih (i+distance)

def root (data : Bytes) (i : Nat) : Board :=
  ⟨min 21 (byte data.shapes (shape data i)), dictionary data 11 i⟩

theorem root_stable (data : Bytes) (i : Nat) : Stable (root data i) :=
  ⟨min_le_left _ _, dictionary_symmetric data 11 i⟩

def retained (data : Bytes) (unit i : Nat) : Bool :=
  let j := cursor data unit + i
  (byte data.kept (j/8)).testBit (j%8)

def bitsAt (words : Nat → Nat) (position width : Nat) : Nat :=
  let limb := position / 8192
  let offset := position % 8192
  let low := words limb >>> offset
  let value := if offset + width ≤ 8192 then low else low ||| (words (limb+1) <<< (8192-offset))
  value &&& ((1 <<< width)-1)

def embeddingBits (data : Bytes) (number : Nat) : Nat :=
  let entry := bitsAt data.entries (30*number) 30
  let first := bitsAt data.first (50*(entry &&& 511)) 50
  let middle := bitsAt data.middle (25*((entry >>> 9) &&& 2047)) 25
  let last := bitsAt data.last (30*(entry >>> 20)) 30
  first ||| (middle <<< 50) ||| (last <<< 75)

def read (data : Bytes) (unit position offset _size : Nat) : Option (Advice × Nat) := do
  let base := start data unit
  let index := bitsAt data.tags (5*(cursor data unit+position)) 5
  let raw := base+offset
  let tag := if index=31 then byte data.instructions raw else
    (0x2a188b0a5eea6b309b47c34bce9cb50dc723d0cd14d2658 >>> (6*index)) &&& 63
  let atByte := if index=31 then raw+1 else raw
  if tag = 22 then return (.high, atByte-base)
  if tag = 23 then
    let (delta, after) ← varint data.instructions 10 atByte
    return (.identical (unit-delta), after-base)
  if tag = 24 ∨ tag = 25 then
    let (delta, after) ← varint data.instructions 10 atByte
    let (number, done) ← varint data.instructions 10 after
    let changes := embeddingBits data number
    let mapped := fun vertex => vertex ^^^ ((changes >>> (5*vertex)) &&& 31)
    if tag = 24 then return (.localCopy (position-delta) mapped, done-base)
    else return (.exterior (unit-delta) mapped, done-base)
  return (.expand (tag%32) (decide (32≤tag)), atByte-base)

def test (data : Bytes) (i : Nat) : Bool :=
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
