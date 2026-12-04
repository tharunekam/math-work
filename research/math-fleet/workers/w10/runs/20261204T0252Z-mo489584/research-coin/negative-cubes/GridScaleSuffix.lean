/- Append after IntegerScale. -/
namespace OMA.CoinCube489584

/-- Any fixed integral grid dilation has arbitrarily large perfect-power
cutoffs, with both the grid width and the integer power base arbitrarily large. -/
theorem exists_grid_perfect_power (C n floor : ℕ) (hC : 0 < C) (hn : 0 < n) :
    ∃ z W : ℕ, floor ≤ z ∧ floor ≤ W ∧ 0 < W ∧ C*W = z^n := by
  let t := max floor 1
  have ht : floor ≤ t := le_max_left _ _
  have htpos : 0 < t := by
    have htone : 1 ≤ t := le_max_right floor 1
    omega
  have htpow := Nat.le_self_pow (by omega : n ≠ 0) t
  have hCpow : 1 ≤ C^(n-1) := Nat.pow_pos hC
  have hz : t ≤ C*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1 ≤ C by omega)
  have hw : t^n ≤ C^(n-1)*t^n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (t^n) hCpow
  refine ⟨C*t,C^(n-1)*t^n,ht.trans hz,ht.trans (htpow.trans hw),htpos.trans_le (htpow.trans hw),?_⟩
  have hsucc : n-1+1=n := by omega
  have hpow : C*C^(n-1) = C^n := by rw [Nat.mul_comm, ← pow_succ, hsucc]
  rw [← Nat.mul_assoc, hpow, mul_pow]

end OMA.CoinCube489584

#check OMA.CoinCube489584.exists_grid_perfect_power
#print axioms OMA.CoinCube489584.exists_grid_perfect_power
