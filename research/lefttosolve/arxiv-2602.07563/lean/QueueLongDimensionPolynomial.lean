import QueuePhysicalCenteredBounds
import QueuePhysicalEnergy
import QueueDimensionTerminal

noncomputable section
open scoped BigOperators
namespace WastlundQueueLongDimensionPolynomial
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueuePhysicalCenteredBounds
open WastlundQueueEnergyRadius WastlundQueueMomentUnits

/-- Whole-disk theorem on a sorted board with an explicit, all-rank height. -/
theorem sorted {m n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hsort : n ≤ m)
    (hsize : 18000*(k:ℝ)*Real.sqrt (k:ℝ) ≤ m) (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    WastlundQueueDeathPolynomial.polynomial m n k z 1 k ≠ 0 := by
  have hk0 : 0 < k := by omega
  obtain ⟨hm,thin,small⟩ := WastlundQueueDimensionTerminal.thickness hk hsize
  let e := energy m n k z
  have hen : (∑ i ∈ Finset.range k, (e (i+1))^2) ≤ 8000/(k:ℝ) := by
    simpa only [e,energy,Nat.add_sub_cancel] using WastlundQueuePhysicalEnergy.actual z hk0 hm hn hsort thin hz
  have hmean : ‖r m n k z k‖/(k:ℝ) ≤ e k := le_max_right _ _
  exact WastlundQueueDimensionTerminal.from_bounds hk hm hn z hz e hen hmean
    (all_degrees z hk0 hm hn thin hz k le_rfl) small

end WastlundQueueLongDimensionPolynomial
