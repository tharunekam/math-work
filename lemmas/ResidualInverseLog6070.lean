import ResidualLogEscape6070

/-! Inverting the Euler estimate for a positive-cardinality residual support. -/

namespace ResidualLogEscape6070

/-- A lower bound for every admissible support, expressed using only the
binary exponent and the fixed numerator. All logarithms are floored in Nat. -/
theorem minimum_support {m N a : Nat}
    (upper : a+1 ≤ 2^m*(m.log2 + N.log2 + 3)) :
    (a+1).log2 ≤ m + ((a+1).log2.log2 + N.log2 + 3).log2 := by
  let L := (a+1).log2
  let T := L.log2 + N.log2 + 3
  change L ≤ m + T.log2
  by_cases small : L ≤ m
  · omega
  have hm : m ≤ L := by omega
  have mono : m.log2 ≤ L.log2 := by
    by_cases zero : m = 0
    · simp [zero]
    · exact (Nat.le_log2 (by omega : L ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le zero) hm)
  have posT : T ≠ 0 := by dsimp [T]; omega
  have Tlt : T < 2^(T.log2+1) :=
    (Nat.log2_lt posT).mp (Nat.lt_succ_self _)
  have comp : 2^L < 2^(m+(T.log2+1)) := by
    calc
      2^L ≤ a+1 := Nat.log2_self_le (Nat.succ_ne_zero a)
      _ ≤ 2^m*(m.log2+N.log2+3) := upper
      _ ≤ 2^m*T := Nat.mul_le_mul_left _ (by dsimp [T]; omega)
      _ < 2^m*2^(T.log2+1) :=
        Nat.mul_lt_mul_of_pos_left Tlt (Nat.pow_pos (by decide : 0 < 2))
      _ = _ := (Nat.pow_add 2 m (T.log2+1)).symm
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp comp
  omega

/-- Every nonempty stripped witness satisfying the original closed product
estimate must meet the explicit lower bound, independently of any cap. -/
theorem minimum_support_of_closed {m N a : Nat} (hm : 0 < m) (hN : 0 < N)
    (bound : m * (2^a + 1) ≤ (2*m*N)^(2^m)) :
    (a+1).log2 - ((a+1).log2.log2 + N.log2 + 3).log2 ≤ m := by
  have h := minimum_support (exponent_bound hm hN bound)
  omega

end ResidualLogEscape6070
