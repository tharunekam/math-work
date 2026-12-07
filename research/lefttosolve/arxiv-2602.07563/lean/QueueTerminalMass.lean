import QueueOccupationTriangle
import QueueHoldingStages

noncomputable section
open scoped BigOperators
namespace WastlundQueuePhysicalProducts
open WastlundQueueOccupationMoments WastlundQueueOccupationRow
open WastlundQueueOccupationNormalization WastlundQueueOccupationTriangle
open WastlundQueueHoldingProducts

theorem zeroMass {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    (∑ r ∈ Finset.range (k+1), stages m n k 0 k r)=1 := by
  have hrad : ‖(0:ℂ)‖ < ((m:ℝ)*n)/k := by
    have hm' : 0 < m := lt_of_lt_of_le hk hm
    have hn' : 0 < n := lt_of_lt_of_le hk hn
    rw [norm_zero]
    positivity
  have total (i : ℕ) (hi : i ≤ k) : F m n k 0 i 0 = 1 := by
    induction i with
    | zero => exact base m n k 0
    | succ i ih =>
      rw [emptyLevel m n k 0 i hk hm hn hi hrad]
      simpa [mixed,price] using ih (by omega : i ≤ k)
  simpa [F,incoming,c] using total k le_rfl

theorem weights {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    ((terminal m n k).map Atom.weight).sum = 1 :=
  terminal_mass m n k (zeroMass hk hm hn)

end WastlundQueuePhysicalProducts
