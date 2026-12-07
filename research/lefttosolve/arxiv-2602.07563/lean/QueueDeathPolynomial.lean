import QueueDeathBinomial
import QueueOccupationMoments

noncomputable section
open scoped BigOperators

namespace WastlundQueueDeathPolynomial
open WastlundQueueDeathBinomial WastlundQueueDeathReference WastlundQueueDeathFlux
open WastlundQueueOccupationMoments WastlundQueueOccupationRow

/-- The complete marked relative death polynomial on the actual board. -/
def polynomial (m n k : ℕ) (z w : ℂ) (i : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (i+1), (i.choose d : ℂ)*w^d*q m n k z i d

theorem reflect (m n k i : ℕ) (z : ℂ) :
    (∑ d ∈ Finset.range (i+1), mass m n k z i d) =
      incoming (i+1) 0 (stages m n k z i) := by
  simp only [incoming,c,Nat.choose_zero_right,Nat.cast_one,one_mul]
  apply Finset.sum_bij (fun d _ => i-d)
  · intro d hd
    exact Finset.mem_range.mpr (by omega)
  · intro d hd e he eq
    simp only [Finset.mem_range] at hd he
    omega
  · intro e he
    simp only [Finset.mem_range] at he
    exact ⟨i-e,Finset.mem_range.mpr (by omega),by omega⟩
  · intro d hd
    simp only [Finset.mem_range] at hd
    simp only [mass,if_pos (show d ≤ i by omega)]

theorem recover_at_one {m n k : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hz : ‖z‖ < ((m:ℝ)*n)/k) (i : ℕ) (hi : i ≤ k) :
    polynomial m n k z 1 i * mass m n k z i 0 =
      incoming (i+1) 0 (stages m n k z i) := by
  rw [← reflect,polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [one_pow,mul_one,expansion,recover hk hm hn hz i d hi]

end WastlundQueueDeathPolynomial
