import SeedValuationSplit
import DonorBudget

/-! A bound for a nonempty positive suffix that retains the residual coefficient of every row. -/

namespace SeedSuffixEstimate

/-- If each suffix exponent is at least `b+1`, its complement has size at least
`52 * 53^b`. The factors in the suffix each contribute their residual coefficient 2057. -/
theorem suffix {rows : List (Nat × Nat)} {A m b L : Nat}
    (form : 53^m + 1 = 2*A*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows)
    (minimum : ∀ v ∈ rows, b+1 ≤ v.2) (exponent : b+1 ≤ m)
    (coefficient : 53^(L+1) ≤ 52*2057^rows.length) :
    b+1 + (rows.map Prod.snd).sum + L ≤ m := by
  have larger : 1 < 2*A := by
    cases A with
    | zero => simp at form
    | succ => omega
  have sign := SeedValuationSplit.sign_bound (rows.map Prod.fst) larger
    (Nat.pow_dvd_pow 53 exponent) form (by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      obtain ⟨c, hc, h⟩ := residuals v hv
      exact Nat.dvd_trans (Nat.pow_dvd_pow 53 (minimum v hv))
        (SeedValuationSplit.row_bounds (by omega) h).2)
  have positive : 0 < 53^b := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at sign
  have complement : 52*53^b ≤ 2*A := by omega
  have product := DonorBudget.product_bound rows residuals
  have lower : 53^(b+1 + (rows.map Prod.snd).sum + L) ≤ 53^m+1 := calc
    _ = 53^(L+1)*(53^b * 53^(rows.map Prod.snd).sum) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    _ ≤ (52*2057^rows.length)*(53^b * 53^(rows.map Prod.snd).sum) :=
      Nat.mul_le_mul_right _ coefficient
    _ = (52*53^b)*(2057^rows.length * 53^(rows.map Prod.snd).sum) := by ac_rfl
    _ ≤ 2*A*(rows.map Prod.fst).prod := Nat.mul_le_mul complement product
    _ = _ := form.symm
  have pos : 0 < 53^m := Nat.pow_pos (by decide)
  have strict : 53^(b+1 + (rows.map Prod.snd).sum + L) < 53^(m+1) := by
    rw [Nat.pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 53)).mp strict
  omega

end SeedSuffixEstimate

