prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case09
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 98784, 98784, 32752, 32744, 163358, 163358, 163358, 163358, 105976, 105464, 104440, 102392, 98808, 98808, 163334, 163334, 98784]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [98784, 0, 98784, 32752, 32744, 163357, 163357, 163357, 163357, 105976, 105464, 104440, 102392, 98808, 98808, 163333, 163333, 98784]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [98784, 98784, 0, 32752, 32744, 163355, 163355, 163355, 163355, 105976, 105464, 104440, 102392, 98808, 98808, 163331, 163331, 98784]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [32752, 32752, 32752, 0, 229383, 229831, 229799, 229735, 229607, 253959, 253959, 253959, 253959, 253447, 245255, 32752, 32752, 32752]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [32744, 32744, 32744, 229383, 0, 229831, 229799, 229735, 229607, 253959, 253959, 253959, 253959, 253447, 245255, 32744, 32744, 32744]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [163358, 163357, 163355, 229831, 229831, 0, 7704, 7704, 7704, 254407, 254407, 254407, 254407, 253447, 245255, 32280, 32280, 32287]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [163358, 163357, 163355, 229799, 229799, 7704, 0, 7704, 7704, 254375, 254375, 254375, 254375, 253447, 245255, 32280, 32280, 32287]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [163358, 163357, 163355, 229735, 229735, 7704, 7704, 0, 7704, 254311, 254311, 254311, 254311, 253447, 245255, 32280, 32280, 32287]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [163358, 163357, 163355, 229607, 229607, 7704, 7704, 7704, 0, 254183, 254183, 254183, 254183, 253447, 245255, 32280, 32280, 32287]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [105976, 105976, 105976, 253959, 253959, 254407, 254375, 254311, 254183, 0, 155655, 155655, 155655, 7672, 7672, 197119, 164351, 105976]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [105464, 105464, 105464, 253959, 253959, 254407, 254375, 254311, 254183, 155655, 0, 155655, 155655, 7160, 7160, 197119, 164351, 105464]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [104440, 104440, 104440, 253959, 253959, 254407, 254375, 254311, 254183, 155655, 155655, 0, 155655, 6136, 6136, 197119, 164351, 104440]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [102392, 102392, 102392, 253959, 253959, 254407, 254375, 254311, 254183, 155655, 155655, 155655, 0, 4088, 4088, 197119, 164351, 102392]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [98808, 98808, 98808, 253447, 253447, 253447, 253447, 253447, 253447, 7672, 7160, 6136, 4088, 0, 504, 197119, 164351, 98808]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [98808, 98808, 98808, 245255, 245255, 245255, 245255, 245255, 245255, 7672, 7160, 6136, 4088, 504, 0, 197119, 164351, 98808]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [163334, 163333, 163331, 32752, 32744, 32280, 32280, 32280, 32280, 197119, 197119, 197119, 197119, 197119, 197119, 0, 32256, 32263]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [163334, 163333, 163331, 32752, 32744, 32280, 32280, 32280, 32280, 164351, 164351, 164351, 164351, 164351, 164351, 32256, 0, 32263]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [98784, 98784, 98784, 32752, 32744, 32287, 32287, 32287, 32287, 105976, 105464, 104440, 102392, 98808, 98808, 32263, 32263, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,9) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case09
#print axioms FleetHelpers.PairMatching.Case09.allRegular
#print axioms FleetHelpers.PairMatching.Case09.matching
