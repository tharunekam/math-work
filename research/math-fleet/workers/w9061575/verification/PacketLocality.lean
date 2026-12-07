import BytePrefix

namespace A257926Finite.BytePacketsProbe

theorem page_byte (bits q : ℕ) :
    BytePrefix.byteAt ((bits >>> (4096*(q/512)))%(2^4096)) (q%512) = BytePrefix.byteAt bits q := by
  apply Nat.eq_of_testBit_eq
  intro t
  change (((((bits >>> (4096*(q/512))) % 2^4096) >>> (8*(q%512))) % 2^8).testBit t) =
    (((bits >>> (8*q)) % 2^8).testBit t)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases ht : t < 8
  · have hz : 8 * (q%512) + t < 4096 := by omega
    simp only [decide_eq_true ht,decide_eq_true hz,Bool.true_and]
    congr 1 <;> omega
  · simp [ht]

end A257926Finite.BytePacketsProbe
