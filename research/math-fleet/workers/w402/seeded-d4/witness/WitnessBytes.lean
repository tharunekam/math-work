import PackedMemo

/-! Decode candidate simple cycles from the packed diagram table. Each decoded candidate is checked against the actual board. -/
namespace W402.WitnessBytes
open W402.PackedMemo

def octets (word : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | position, count + 1 => byte word position + 256 * octets word (position+1) count

def interior : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, code => code % 32 :: interior count (code / 32)

def entries (word : Nat → Nat) (pivot target limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, position =>
      if limit ≤ position then []
      else
        let tag := byte word position
        let label := tag % 32
        let level := tag / 32
        let middle := if level = 0 then 2 else if level = 1 then 6 else 14
        let width := (5*middle + 7) / 8
        if target < label then []
        else if label = target then
          pivot :: (interior middle (octets word (position+1) width) ++ [target])
        else entries word pivot target limit fuel (position+1+width)

def findPhase (word : Nat → Nat) (pivot phase target : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, position =>
      let current := byte word position
      if current = 255 ∨ phase < current then []
      else
        let finish := position + 2 + byte word (position+1)
        if phase = current then entries word pivot target finish 22 (position+2)
        else findPhase word pivot phase target fuel finish

def lookup (offsets data : Nat → Nat) (position pivot phase target : Nat) : List Nat :=
  findPhase data pivot phase target 23 (octets offsets (3*position) 3)

end W402.WitnessBytes
