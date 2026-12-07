import Init

/-! Read the original byte streams without projecting from a large structured array.
Every decoded reference is subsequently checked by the marked graph embedding test. -/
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

structure Cursor where
  pivotBit : Nat
  referenceByte : Nat
  previousReference : Nat

def Cursor.decode (packed : Nat) : Cursor :=
  ⟨packed &&& 1048575, (packed >>> 20) &&& 1048575, packed >>> 40⟩

def Cursor.encode (cursor : Cursor) : Nat :=
  cursor.pivotBit + (cursor.referenceByte <<< 20) + (cursor.previousReference <<< 40)

structure Reference where
  source : Nat
  permutation : Nat
  nextByte : Nat

/-- The caller has already read the delta naming this reference's current position. -/
def reference (word : Nat → Nat) (position afterDelta : Nat) : Option Reference := do
  let (distance, afterDistance) ← varint word 10 afterDelta
  let (size, afterSize) ← varint word 10 afterDistance
  let (rank, afterRank) ← varint word 10 afterSize
  if size > 21 then none else do
    let packed ← permutation size rank
    pure ⟨position - distance, packed, afterRank⟩

def pivotWidth (count : Nat) : Nat :=
  if count ≤ 1 then 0 else (count - 1).log2 + 1

def pivotRank (word : Nat → Nat) (offset count : Nat) : Nat × Nat :=
  let width := pivotWidth count
  let position := offset / 8
  let bits := byte word position + (byte word (position + 1) <<< 8)
  ((bits >>> (offset % 8)) &&& ((1 <<< width) - 1), offset + width)

theorem varint_example : varint (fun _ => 0x0784) 10 0 = some (900, 2) := by
  decide +kernel

theorem permutation_example :
    (permutation 5 5).map (fun packed => (List.range 5).map (image packed)) =
      some [0, 1, 4, 3, 2] := by
  decide +kernel

theorem cursor_example :
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).pivotBit = 462287 ∧
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).referenceByte = 76510 ∧
    (Cursor.decode (Cursor.encode ⟨462287, 76510, 169647⟩)).previousReference = 169647 := by
  decide +kernel

end W402.PackedMemo

#print axioms W402.PackedMemo.varint_example
#print axioms W402.PackedMemo.permutation_example
#print axioms W402.PackedMemo.cursor_example
