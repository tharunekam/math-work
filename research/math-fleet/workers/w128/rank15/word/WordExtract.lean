import Gather

namespace FourTermInterval.Rank15.Word

private def cut (word width : Nat) := word &&& (2^width - 1)

private theorem cut_eq (m a d w packed : Nat) (hw : w ≤ 15)
    (bits : ∀ i, i < 15 → packed.testBit i = m.testBit (a+i*d)) :
    cut packed w = extract m.testBit a d w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [cut, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < w
  · simp [hi, bits i (by omega), extract_bit _ _ _ _ _ hi]
  · have hpow : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (extract_lt m.testBit a d w) hpow)
    simp [hi, hfalse]

/-- Packed word implementation for the four strides of the twelve 45-position
covers, with the mathematical extraction as fallback for other chunk shapes. -/
def wordExtract (m a d w : Nat) : Nat :=
  let x := m >>> a
  if w ≤ 15 then
    if d = 1 then cut x w else
    if d = 2 then cut (gather2 x) w else
    if d = 3 then cut (gather3 x) w else
    if d = 4 then cut (gather4 x) w else extract m.testBit a d w
  else extract m.testBit a d w

theorem wordExtract_eq (m a d w : Nat) : wordExtract m a d w = extract m.testBit a d w := by
  unfold wordExtract
  by_cases hw : w ≤ 15
  · simp only [hw, if_true]
    by_cases h1 : d = 1
    · subst d
      simp only [if_true]
      apply cut_eq _ _ _ _ _ hw
      intro i _
      simp [Nat.testBit_shiftRight]
    simp only [h1, if_false]
    by_cases h2 : d = 2
    · subst d
      simp only [if_true]
      apply cut_eq _ _ _ _ _ hw
      intro i hi
      rw [gather2_bit _ _ hi, Nat.testBit_shiftRight]
    simp only [h2, if_false]
    by_cases h3 : d = 3
    · subst d
      simp only [if_true]
      apply cut_eq _ _ _ _ _ hw
      intro i hi
      rw [gather3_bit _ _ hi, Nat.testBit_shiftRight]
    simp only [h3, if_false]
    by_cases h4 : d = 4
    · subst d
      simp only [if_true]
      apply cut_eq _ _ _ _ _ hw
      intro i hi
      rw [gather4_bit _ _ hi, Nat.testBit_shiftRight]
    simp [h4]
  · simp [hw]

#print axioms wordExtract_eq
end FourTermInterval.Rank15.Word
