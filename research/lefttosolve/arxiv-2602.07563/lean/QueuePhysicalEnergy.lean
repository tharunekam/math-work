import QueuePhysicalMean
import QueueDegreeOneRectangle

noncomputable section
open scoped BigOperators
namespace WastlundQueuePhysicalEnergy
open WastlundQueueScaledDeathRow WastlundQueuePhysicalMean WastlundQueueDegreeOne

theorem identify {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) :
    G m n k (i+1) z=literalG m n k ((i:ℝ)+1) (normalized m n k z) ∧
    H m k (i+1)=Complex.ofReal (literalH m k ((i:ℝ)+1)) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans hm).ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsub : (m:ℂ)-((i:ℂ)+1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m≠i+1 by omega))
  have hden : 1-((i:ℂ)+1)/m = ((m:ℂ)-((i:ℂ)+1))/m := by
    field_simp [hm']
  constructor
  · unfold G literalG
    rw [pivot_identification z hk hm.le hn]
    push_cast
    rw [hden]
    field_simp [hm',hsub] <;> ring
  · unfold H literalH
    push_cast
    rw [hden]
    field_simp [hk',hm',hsub] <;> ring

theorem actual {m n k : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hsort : n ≤ m) (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (∑ i ∈ Finset.range k, (max ‖r m n k z (i+1)-r m n k z i‖
      (‖r m n k z (i+1)‖/(i+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  apply rectangle_energy (normalized m n k z) (r m n k z) hk hn hsort hthin
    (normalized_disk hk hm.le hn hz) (zero m n k z)
  intro i hi
  have full := WastlundQueuePhysicalMean.row hk hm hn (by omega : i+1 ≤ k) hz
  obtain ⟨hG,hH⟩ := identify z hk hm hn (by omega : i+1 ≤ k)
  rw [hG,hH] at full
  exact full

end WastlundQueuePhysicalEnergy
