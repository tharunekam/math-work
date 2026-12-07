prelude
import RamseyPaleyPerfectHash
import Init.Data.AC
import Init.Data.Nat.Lemmas

namespace Erdos77PaleyPerfectHash

def hashRows (n : Nat) := 201^n / 200^n

private theorem commuting_powers (a m n : Nat) : (a^m)^n = (a^n)^m := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m n]

theorem sample_count_small {n : Nat} (pos : n ≠ 0) : (hashRows n)^5 * 601^n < 625^n := by
  have base : 601*201^5 < 625*200^5 := by decide +kernel
  have h := Nat.pow_le_pow_left (Nat.div_mul_le_self (201^n) (200^n)) 5
  have scaled : (hashRows n)^5 * 601^n * (200^n)^5 < 625^n * (200^n)^5 := calc
    _ = (hashRows n * 200^n)^5 * 601^n := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (201^n)^5 * 601^n := Nat.mul_le_mul_right _ h
    _ = (601*201^5)^n := by rw [Nat.mul_pow,commuting_powers 201 n 5,Nat.mul_comm]
    _ < (625*200^5)^n := Nat.pow_lt_pow_left base pos
    _ = _ := by rw [Nat.mul_pow,commuting_powers 200 5 n]
  by_cases want : (hashRows n)^5 * 601^n < 625^n
  · exact want
  · have reverse : 625^n ≤ (hashRows n)^5 * 601^n := by omega
    exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ reverse) scaled)

/-- Dimension 324 already supports five rows; the remaining dimensions grow
without bound. The large integer check is native kernel reduction. -/
theorem five_rows_at_324 : 5 ≤ hashRows 324 := by decide +kernel

end Erdos77PaleyPerfectHash

#print axioms Erdos77PaleyPerfectHash.sample_count_small
#print axioms Erdos77PaleyPerfectHash.five_rows_at_324
