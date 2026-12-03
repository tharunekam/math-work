import Mathlib.Data.Nat.Bitwise

/-! Bit-index facts used to keep assignments separate inside a packed board.
These are generic lemmas and do not assert closure of a Green14 instance. -/

namespace Green14Packed

def lowMask (n : Nat) : Nat := (1 <<< n) - 1

theorem lane_index_lt_iff {width lane : Nat} (hlane : lane < width)
    (point bound : Nat) :
    point * width + lane < bound * width ↔ point < bound := by
  constructor
  · intro hi
    by_contra hn
    have hbp : bound ≤ point := by omega
    have hm := Nat.mul_le_mul_right width hbp
    omega
  · intro hp
    have ha : point * width + lane < (point + 1) * width := by
      simpa only [Nat.add_mul, Nat.one_mul] using
        Nat.add_lt_add_left hlane (point * width)
    exact lt_of_lt_of_le ha (Nat.mul_le_mul_right width (Nat.succ_le_of_lt hp))

theorem lane_shift_le_iff {width lane : Nat} (hlane : lane < width)
    (point distance : Nat) :
    distance * width ≤ point * width + lane ↔ distance ≤ point := by
  have h := lane_index_lt_iff hlane point distance
  omega

theorem lowMask_lane {width lane : Nat} (hlane : lane < width)
    (point bound : Nat) :
    (lowMask (bound * width)).testBit (point * width + lane) =
      decide (point < bound) := by
  simp only [lowMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    lane_index_lt_iff hlane]

theorem shiftRight_lane (bits width point distance lane : Nat) :
    (bits >>> (distance * width)).testBit (point * width + lane) =
      bits.testBit ((point + distance) * width + lane) := by
  rw [Nat.testBit_shiftRight]
  congr 1
  simp only [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem lane_sub_index {width lane point distance : Nat}
    (hd : distance ≤ point) :
    point * width + lane - distance * width = (point - distance) * width + lane := by
  have hm := Nat.mul_le_mul_right width hd
  rw [Nat.add_comm (point * width) lane, Nat.add_sub_assoc hm,
    ← Nat.sub_mul, Nat.add_comm]

theorem shiftLeft_lane {width lane : Nat} (hlane : lane < width)
    (bits point distance : Nat) :
    (bits <<< (distance * width)).testBit (point * width + lane) =
      (decide (distance ≤ point) && bits.testBit ((point - distance) * width + lane)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hd : distance ≤ point
  · have hm : distance * width ≤ point * width + lane :=
      (lane_shift_le_iff hlane point distance).2 hd
    simp only [hm, hd, decide_true, Bool.true_and, lane_sub_index hd]
  · have hm : ¬ distance * width ≤ point * width + lane := by
      simpa only [lane_shift_le_iff hlane point distance] using hd
    simp only [hm, hd, decide_false, Bool.false_and]

theorem progression_lane_index (start offset distance width lane : Nat) :
    (start * width + lane) + offset * (distance * width) =
      (start + offset * distance) * width + lane := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end Green14Packed

#check Green14Packed.lowMask_lane
#check Green14Packed.shiftLeft_lane
#check Green14Packed.shiftRight_lane
#print axioms Green14Packed.lowMask_lane
#print axioms Green14Packed.shiftLeft_lane
#print axioms Green14Packed.shiftRight_lane
