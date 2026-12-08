import ResidualEffectiveConclusion

set_option warningAsError true

namespace ResidualEffectiveBound

/-- After each removal the numerator bound U is replaced by 2 M U². -/
def envelope (M : Nat) : Nat → Nat → Nat
  | 0, U => U
  | k+1, U => envelope M k (2*M*U*U)

theorem le_envelope (M k U : Nat) (hm : 0 < M) : U ≤ envelope M k U := by
  induction k generalizing U with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    apply Nat.le_trans _ (ih (2*M*U*U))
    cases U with
    | zero => exact Nat.zero_le _
    | succ u =>
      have one : 1 ≤ 2*M := by omega
      have grow := Nat.mul_le_mul (Nat.mul_le_mul_right (u+1) one) (show 1 ≤ u+1 by omega)
      simpa only [Nat.one_mul, Nat.mul_one] using grow

/-- Uniform effective cutoff, with the same recurrence used in the exact search. -/
theorem sharp_parameter_bound (M k U D N b : Nat) (ps : List Nat) (hD : 0 < D)
    (hlen : ps.length ≤ k) (hk : k ≤ M) (hN : N ≤ U)
    (bal : D*(b+1)*numerator ps = N*b*denominator ps) :
    b+1 ≤ 2*envelope M k U := by
  induction k generalizing U D N b ps with
  | zero =>
    exact Nat.le_trans (parameter_bound 0 D N b ps hD hlen bal) (Nat.mul_le_mul_left 2 hN)
  | succ k ih =>
    have hm : 0 < M := by omega
    by_cases small : b+1 ≤ 2*U
    · exact Nat.le_trans small (Nat.mul_le_mul_left 2 (le_envelope M (k+1) U hm))
    have big : 2*N < b+1 := by omega
    have ne : 0 < ps.length := by
      cases ps with
      | nil =>
        simp only [numerator, denominator, Nat.mul_one] at bal
        have cut := empty_parameter_bound D N b hD bal
        omega
      | cons x xs => exact Nat.zero_lt_succ _
    obtain ⟨p, hp, hpbound⟩ := exists_small_factor D N b ps hD big ne bal
    obtain ⟨rs, hl, hnum, hden⟩ := strip_factor hp
    have fac := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) (Nat.le_trans hlen hk)
    have hle : p ≤ 2*U*M := by omega
    have numerator_bound : N*p ≤ 2*M*U*U := by
      calc
        _ ≤ U*(2*U*M) := Nat.mul_le_mul hN hle
        _ = _ := by ac_rfl
    apply ih (2*M*U*U) (D*(p+1)) (N*p) b rs (Nat.mul_pos hD (by omega))
      (by omega) (by omega) numerator_bound
    rw [hnum, hden] at bal
    calc
      _ = D*(b+1)*((p+1)*numerator rs) := by ac_rfl
      _ = N*b*(p*denominator rs) := bal
      _ = _ := by ac_rfl

end ResidualEffectiveBound
