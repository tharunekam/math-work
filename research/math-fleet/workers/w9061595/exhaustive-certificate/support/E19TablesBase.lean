import EnumCodes

namespace E19Data

/-- Decode precisely n low radix-b digits, retaining explicit leading zeroes. -/
def digits : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, b, w => w % b :: digits n b (w / b)

/-- A fused word contains d triple indices, d colors and the label-table index. -/
def stateWord (d w : Nat) : E19Enum.State := digits d 165 w

def witnessWord (d w : Nat) : Nat × List Nat :=
  let high := w / 165^d
  (high / 11^d, digits d 11 high)

def stateArray (d : Nat) (words : Array Nat) : Array E19Enum.State :=
  words.map (stateWord d)

def witnessArray (d : Nat) (words : Array Nat) : Array (Nat × List Nat) :=
  words.map (witnessWord d)

/-- Flatten the original row order of the table chunks. -/
def wordArray (blocks : List (Array Nat)) : Array Nat :=
  (blocks.flatMap (fun b => b.toList)).toArray

end E19Data
