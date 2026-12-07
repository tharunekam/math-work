import ConcreteSieve
namespace A257926Finite.BitSieve

def primeBits : ℕ := (2^200001-1) ^^^ (compositeBits ||| 3)

theorem primeBits_correct (n : ℕ) (hu : n ≤ 200000) :
    primeBits.testBit n = true ↔ n.Prime := by
  have hh : (2^200001-1 : ℕ).testBit n = true := by
    simpa only [Nat.testBit_two_pow_sub_one] using (decide_eq_true (by omega : n < 200001))
  by_cases small : n < 2
  · have three : (3 : ℕ).testBit n = true := by interval_cases n <;> decide
    have np : ¬ n.Prime := by interval_cases n <;> decide
    rw [primeBits,Nat.testBit_xor,Nat.testBit_or,hh,three]
    simp [np]
  have hn : 2 ≤ n := by omega
  have hs : (3 : ℕ).testBit n = false := Nat.testBit_lt_two_pow (by
    have h := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega)
  rw [primeBits,Nat.testBit_xor,Nat.testBit_or,hs,hh]
  cases hb : compositeBits.testBit n <;> simpa [hb] using bitPrime hn hu
end A257926Finite.BitSieve
