import ResidualSharpBound

set_option warningAsError true

namespace ResidualEffectiveBound

/-- Closed form avoiding natural-number subtraction in the power of 2 M. -/
theorem scaled_envelope (M k U : Nat) :
    2*M*envelope M k U = (2*M*U)^(2^k) := by
  induction k generalizing U with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope, ih]
    have step : 2*M*(2*M*U*U) = (2*M*U)^2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    rw [step, ← Nat.pow_mul, Nat.pow_succ]
    congr 1
    omega

/-- Division-free closed upper bound in terms of the fixed numerator and slot count. -/
theorem closed_parameter_bound (M D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ M) (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    M*(b+1) ≤ (2*M*N)^(2^M) := by
  have hb := sharp_parameter_bound M M N D N b ps hD hlen (Nat.le_refl _) (Nat.le_refl _) bal
  calc
    _ ≤ M*(2*envelope M M N) := Nat.mul_le_mul_left M hb
    _ = 2*M*envelope M M N := by ac_rfl
    _ = _ := scaled_envelope M M N

end ResidualEffectiveBound
