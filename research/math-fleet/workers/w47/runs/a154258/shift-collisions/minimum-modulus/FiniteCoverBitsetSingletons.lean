import FiniteCoverBitsets

namespace A154258.FiniteCoverBitsets

theorem positions_two_pow (width choice : Nat) (within : choice < width) :
    positions width (2 ^ choice) = {choice} := by
  ext index
  simp only [mem_positions, Nat.testBit_two_pow, decide_eq_true_eq,
    Finset.mem_singleton]
  omega

#print axioms positions_two_pow

end A154258.FiniteCoverBitsets
