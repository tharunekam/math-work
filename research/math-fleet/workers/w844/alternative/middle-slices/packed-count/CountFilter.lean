import OMAReductions.W844PackedCount

namespace W844.PackedCount

theorem count_filter {n z : ℕ} (hz : z < 2^n) (size : n ≤ 524286) :
    count ((n+31)/32) z = ((Finset.range n).filter (fun i => z.testBit i)).card := by
  let k := (n+31)/32
  have cover : n ≤ 32*k := by dsimp [k]; omega
  have small : 32*k < 4294967295 := by dsimp [k]; omega
  change count k z = _
  rw [count_eq _ _ small]
  have same : (Finset.range (32*k)).filter (fun i => z.testBit i) =
      (Finset.range n).filter (fun i => z.testBit i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨?_, h⟩
      by_contra! hi
      have bound := hz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.testBit_lt_two_pow bound] at h
      exact Bool.noConfusion h
    · rintro ⟨hi, h⟩
      exact ⟨hi.trans_le cover, h⟩
  rw [← same, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases z.testBit i <;> rfl


end W844.PackedCount
