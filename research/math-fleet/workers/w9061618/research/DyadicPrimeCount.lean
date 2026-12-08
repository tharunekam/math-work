module

public import Mathlib.NumberTheory.Chebyshev

public section

namespace DenseSidon.PrimeCount

/-- The natural-number version of the Chebyshev lower bound on a dyadic interval.
The binomial and prime-power inequalities used in the proof of Chebyshev's
estimate allow the logarithms to be eliminated before making any casts. -/
theorem dyadic (L : ℕ) :
    2 ^ L ≤ L * Nat.primeCounting (2 ^ L) + (L + 1) := by
  let n := 2 ^ L
  have hpos : 0 < n := Nat.two_pow_pos L
  have hlcm : Nat.lcmUpto n ≤ n ^ n.primeCounting := calc
    Nat.lcmUpto n = ∏ p ∈ n.primesLE, p ^ p.log n := Nat.lcmUpto_eq_prod_pow_log n
    _ ≤ ∏ _p ∈ n.primesLE, n :=
      Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hpos.ne'
    _ = n ^ n.primeCounting := by
      rw [Finset.prod_const, Nat.primesLE_card_eq_primeCounting]
  have hnext : n + 1 ≤ 2 ^ (L + 1) := by
    change n + 1 ≤ 2 ^ (L + 1)
    rw [pow_succ]
    change n + 1 ≤ n * 2
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
    _ ≤ 2 ^ (L + 1) * n ^ n.primeCounting := Nat.mul_le_mul hnext hlcm
    _ = 2 ^ (L * n.primeCounting + (L + 1)) := by
      change 2 ^ (L + 1) * (2 ^ L) ^ n.primeCounting = _
      rw [← pow_mul, ← pow_add, Nat.add_comm (L + 1)]

#print axioms dyadic

end DenseSidon.PrimeCount
