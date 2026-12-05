import RankWindow

namespace FourTermInterval.Rank15.Word

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def gather2 (x : Nat) : Nat :=
  let y0 := x &&& 0x15555555
  let y1 := (y0 ||| (y0 >>> 1)) &&& 0x13333333
  let y2 := (y1 ||| (y1 >>> 2)) &&& 0x70f0f0f
  let y3 := (y2 ||| (y2 >>> 4)) &&& 0x7f00ff
  let y4 := (y3 ||| (y3 >>> 8)) &&& 0x7fff
  y4

theorem gather2_bit (x i : Nat) (hi : i < 15) :
    (gather2 x).testBit i = x.testBit (i*2) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {ground := true}) only [gather2, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftRight, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]

def gather3 (x : Nat) : Nat :=
  let y0 := x &&& 0x49249249249
  let y1 := (y0 ||| (y0 >>> 2)) &&& 0x430c30c30c3
  let y2 := (y1 ||| (y1 >>> 4)) &&& 0x700f00f00f
  let y3 := (y2 ||| (y2 >>> 8)) &&& 0x7f0000ff
  let y4 := (y3 ||| (y3 >>> 16)) &&& 0x7fff
  y4

theorem gather3_bit (x i : Nat) (hi : i < 15) :
    (gather3 x).testBit i = x.testBit (i*3) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {ground := true}) only [gather3, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftRight, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]

def gather4 (x : Nat) : Nat :=
  let y0 := x &&& 0x111111111111111
  let y1 := (y0 ||| (y0 >>> 3)) &&& 0x103030303030303
  let y2 := (y1 ||| (y1 >>> 6)) &&& 0x7000f000f000f
  let y3 := (y2 ||| (y2 >>> 12)) &&& 0x7f000000ff
  let y4 := (y3 ||| (y3 >>> 24)) &&& 0x7fff
  y4

theorem gather4_bit (x i : Nat) (hi : i < 15) :
    (gather4 x).testBit i = x.testBit (i*4) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {ground := true}) only [gather4, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftRight, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false]

end FourTermInterval.Rank15.Word
