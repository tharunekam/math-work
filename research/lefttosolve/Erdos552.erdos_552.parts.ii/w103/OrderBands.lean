import AllOrders
import Init.Data.Nat.Sqrt.Lemmas

namespace Ramsey552

private theorem le_sqrt_square {a n : Nat} : a ≤ n.sqrt ↔ a ^ 2 ≤ n := by
  constructor
  · intro h
    simpa [Nat.pow_two] using (Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le n))
  · intro h
    by_cases bound : a ≤ n.sqrt
    · exact bound
    · have step : n.sqrt.succ ≤ a := by omega
      have high := Nat.mul_self_le_mul_self step
      have low := Nat.lt_succ_sqrt n
      simp [Nat.pow_two] at h
      omega

/-- Every sufficiently large order prescribes the indicated even degree exactly in its band. -/
theorem scheduled_square_band {n c k : Nat} (high : c+1 ≤ n.sqrt) (even : k % 2 = 0) :
    scheduledDegree n.sqrt c = k ↔ (k+c+1)^2 ≤ n ∧ n < (k+c+3)^2 := by
  rw [degree_band high even, ← le_sqrt_square]
  have upper : n < (k+c+3)^2 ↔ n.sqrt < k+c+3 := by
    have h := le_sqrt_square (a:=k+c+3) (n:=n)
    omega
  rw [upper]
  omega

/-- At fixed c, one threshold for all sufficiently large orders is equivalent to one
threshold for even degrees and *every* order in each corresponding half-open band. -/
theorem eventual_square_bands (regular : Nat → Nat → Prop) (c : Nat) :
    (∃ N₀, ∀ n ≥ N₀, regular n (scheduledDegree n.sqrt c)) ↔
      ∃ K₀, ∀ k ≥ K₀, k % 2 = 0 → ∀ n, (k+c+1)^2 ≤ n →
        n < (k+c+3)^2 → regular n k := by
  constructor
  · rintro ⟨N₀, h⟩
    refine ⟨N₀, ?_⟩
    intro k hk even n lo hi
    have base : k+c+1 ≤ n.sqrt := le_sqrt_square.mpr lo
    have hkpos : N₀ ≤ (k+c+1)^2 := by
      have h1 : 1 ≤ k+c+1 := by omega
      have step := Nat.mul_le_mul_left (k+c+1) h1
      simp [Nat.pow_two] at *
      omega
    have exact_degree := (scheduled_square_band (by omega : c+1 ≤ n.sqrt) even).mpr ⟨lo,hi⟩
    simpa [exact_degree] using h n (Nat.le_trans hkpos lo)
  · rintro ⟨K₀, h⟩
    refine ⟨(K₀+c+3)^2, ?_⟩
    intro n hn
    have room : K₀+c+3 ≤ n.sqrt := le_sqrt_square.mpr hn
    let k := scheduledDegree n.sqrt c
    have even : k % 2 = 0 := by dsimp [k, scheduledDegree]; omega
    have large : K₀ ≤ k := by dsimp [k, scheduledDegree]; omega
    have band := (scheduled_square_band (by omega : c+1 ≤ n.sqrt) even).mp (rfl : scheduledDegree n.sqrt c = k)
    exact h k large even n band.1 band.2

#print axioms scheduled_square_band
#print axioms eventual_square_bands
end Ramsey552
