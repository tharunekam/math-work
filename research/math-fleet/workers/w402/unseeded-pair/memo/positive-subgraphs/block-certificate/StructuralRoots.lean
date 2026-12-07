import BlockData

namespace W402.StructuralRoots
open W402.GrowthProgram W402.PackedMemo
open W402.ConcreteMemo (Stable)
open W402.BlockData (Bytes shape)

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

end W402.StructuralRoots
