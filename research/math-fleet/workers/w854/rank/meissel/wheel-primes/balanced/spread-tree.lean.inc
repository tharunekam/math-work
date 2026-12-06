private def spreadTree : ℕ → ℕ → ℕ
  | 0, x => spreadByte x
  | d+1, x =>
      let k := 2^d
      (spreadTree d (x >>> (8*k)) <<< (30*k)) ||| (spreadTree d x % 2^(30*k))

private theorem spreadTree_spec (d x q r : ℕ) (hq : q < 2^d) (hr : r < 8) :
    (spreadTree d x).testBit (30*q+(number r-1)) = x.testBit (8*q+r) := by
  induction d generalizing x q with
  | zero =>
    have hzero : q = 0 := by simpa using hq
    subst q
    simpa [spreadTree] using spreadByte_spec x r hr
  | succ d ih =>
    have hlim : number r - 1 < 30 := by simpa [Nat.mod_eq_of_lt hr] using residue_lt r
    have half : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
    by_cases hq0 : q < 2^d
    · have small : 30*q+(number r-1) < 30*2^d := by omega
      rw [spreadTree, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      simp only [Nat.not_le.mpr small, decide_false, Bool.false_and, Bool.false_or, small,
        decide_true, Bool.true_and]
      exact ih x q hq0
    · have upper : 30*2^d ≤ 30*q+(number r-1) := by omega
      have rest : q-2^d < 2^d := by omega
      have idx : 30*q+(number r-1) - 30*2^d = 30*(q-2^d)+(number r-1) := by omega
      rw [spreadTree, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      simp only [upper, decide_true, Bool.true_and, Nat.not_lt.mpr upper, decide_false,
        Bool.false_and, Bool.or_false, idx]
      rw [ih _ _ rest, Nat.testBit_shiftRight]
      congr 1
      omega
