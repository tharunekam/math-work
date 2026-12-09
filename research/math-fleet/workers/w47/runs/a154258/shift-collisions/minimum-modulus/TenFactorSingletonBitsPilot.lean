import FiniteCoverBitsetSingletons

namespace A154258.FiniteCoverBitsets

theorem single_bit_zero : positions 5148 1 = {0} := by
  exact positions_two_pow 5148 0 (by decide)

theorem single_bit_3665 : positions 5148 (2 ^ 3665) = {3665} := by
  exact positions_two_pow 5148 3665 (by decide)

#print axioms positions_two_pow
#print axioms single_bit_zero
#print axioms single_bit_3665

end A154258.FiniteCoverBitsets
