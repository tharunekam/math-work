import FiniteCoverBitsets

namespace A154258.FiniteCoverBitsets

theorem positions_two_pow (width choice : Nat) (within : choice < width) :
    positions width (2 ^ choice) = {choice} := by
  ext index
  simp only [mem_positions, Nat.testBit_two_pow, decide_eq_true_eq,
    Finset.mem_singleton]
  omega

theorem single_bit_zero : positions 5148 1 = {0} := by
  exact positions_two_pow 5148 0 (by decide)

theorem single_bit_3665 : positions 5148 (2 ^ 3665) = {3665} := by
  exact positions_two_pow 5148 3665 (by decide)

#print axioms positions_two_pow
#print axioms single_bit_zero
#print axioms single_bit_3665

end A154258.FiniteCoverBitsets
