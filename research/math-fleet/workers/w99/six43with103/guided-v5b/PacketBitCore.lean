prelude
import Init.Data.Nat.Bitwise.Lemmas
theorem packet_all_bits {seen n i : Nat} {next : Bool}
    (ok : ((seen == 2^(3*n)-1) && next) = true) (hi : i<3*n) :
    seen.testBit i = true := by
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi
#print axioms packet_all_bits
