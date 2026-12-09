import Init

/-! Numerical growth in the bounded residual Euler-product estimate. -/

namespace ResidualLogEscape6070

/-- Taking a binary logarithm of the closed bounded-support estimate. -/
theorem exponent_bound {m N a : Nat} (hm : 0 < m) (hN : 0 < N)
    (bound : m * (2 ^ a + 1) ≤ (2 * m * N) ^ (2 ^ m)) :
    a + 1 ≤ 2^m * (m.log2 + N.log2 + 3) := by
  have left : 2^a < (2*m*N)^(2^m) := by
    have h := Nat.mul_le_mul_right (2^a+1) (show 1 ≤ m from hm)
    rw [Nat.one_mul] at h
    omega
  have mhi : m ≤ 2^(m.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _))
  have nhi : N ≤ 2^(N.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).1 (Nat.lt_succ_self _))
  have coeff : 2*m*N ≤ 2^(m.log2+N.log2+3) := by
    calc
      2*m*N ≤ 2 * 2^(m.log2+1) * 2^(N.log2+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 mhi) nhi
      _ = 2^((m.log2+1)+(N.log2+1)+1) := by
        rw [Nat.pow_succ 2 ((m.log2+1)+(N.log2+1)), Nat.pow_add 2 (m.log2+1) (N.log2+1)]
        ac_rfl
      _ = _ := by congr 1; omega
  have upper := Nat.pow_le_pow_left coeff (2^m)
  have lift := Nat.lt_of_lt_of_le left upper
  rw [← Nat.pow_mul, Nat.mul_comm (m.log2+N.log2+3)] at lift
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lift

private theorem square_growth (k : Nat) : (k+4)*(k+4) ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let t := k+4
    have grow : 3*t ≤ t*t := Nat.mul_le_mul_right t (by dsimp [t]; omega)
    have step : (t+1)*(t+1) ≤ t*t + t*t := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have ht : 4 ≤ t := by dsimp [t]; omega
      omega
    change (t+1)*(t+1) ≤ 2^(t+1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans step (Nat.add_le_add ih ih)

/-- A cap of the form (m+1)2^m ≤ C(a+1) suffices for finiteness,
even when no bound has been assumed on the witness cardinality m. -/
theorem quantitative_cutoff (N C : Nat) :
    ∃ A : Nat, ∀ a m : Nat, 1 ≤ m →
      a+1 ≤ 2^m*(m.log2 + N.log2 + 3) →
      (m+1)*2^m ≤ C*(a+1) → a ≤ A := by
  let K := N.log2+3
  let W := C + C*K + 4
  let M := C*(W+K)
  refine ⟨2^M*(W+K), ?_⟩
  intro a m hm upper density
  have up : a+1 ≤ 2^m*(m.log2+K) := by simpa only [K, Nat.add_assoc] using upper
  have prod : (m+1)*2^m ≤ (C*(m.log2+K))*2^m := by
    calc
      _ ≤ C*(a+1) := density
      _ ≤ C*(2^m*(m.log2+K)) := Nat.mul_le_mul_left C up
      _ = _ := by ac_rfl
  have size := Nat.le_of_mul_le_mul_right prod (Nat.pow_pos (by decide : 0 < 2))
  have lower : 2^m.log2 ≤ m := Nat.log2_self_le (by omega)
  have log_bound : m.log2 ≤ W := by
    by_cases small : m.log2 < 4
    · dsimp [W]; omega
    have sq := square_growth (m.log2-4)
    have eqn : m.log2-4+4 = m.log2 := by omega
    rw [eqn] at sq
    apply Nat.le_of_not_gt
    intro large
    have cw : C+1 ≤ m.log2 := by dsimp [W] at large; omega
    have scaled := Nat.mul_le_mul_right m.log2 cw
    rw [Nat.add_mul, Nat.one_mul] at scaled
    rw [Nat.mul_add] at size
    dsimp [W] at large
    omega
  have m_bound : m ≤ M :=
    Nat.le_trans (by omega : m ≤ C*(m.log2+K))
      (Nat.mul_le_mul_left C (Nat.add_le_add_right log_bound K))
  have p_bound := Nat.pow_le_pow_of_le (by decide : 1 < 2) m_bound
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans up (Nat.mul_le_mul p_bound (Nat.add_le_add_right log_bound K)))

end ResidualLogEscape6070
