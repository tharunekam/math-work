import Mathlib

/-! Counting lemmas used in the conditional nine-label census pruning. -/
namespace MO364725.Resume.EighteenCubicPruned

theorem completion_count_bounds (selected remaining freeIn freeOut addIn addOut : ℕ)
    (h : addIn + addOut = remaining) (hi : addIn ≤ freeIn)
    (ho : addOut ≤ freeOut) :
    selected + (remaining - freeOut) ≤ selected + addIn ∧
    selected + addIn ≤ selected + min remaining freeIn := by omega

theorem surplus_two_interval (a b c rowLo rowHi colLo colHi : ℤ)
    (h : b = a + 2) (total : a + c = 16)
    (ha : 4 ≤ a) (hc : 4 ≤ c)
    (hlo : rowLo ≤ a) (hhi : a ≤ rowHi)
    (clo : colLo ≤ b) (chi : b ≤ colHi) :
    max 4 (max rowLo (colLo - 2)) ≤ a ∧
    a ≤ min 12 (min rowHi (colHi - 2)) := by
  constructor
  · exact max_le ha (max_le hlo (by omega))
  · exact le_min (by omega) (le_min hhi (by omega))

theorem infeasible_interval (lo hi a : ℤ) (hlo : lo ≤ a)
    (hhi : a ≤ hi) : lo ≤ hi := le_trans hlo hhi

theorem aggregate_bounds {ι : Type*} (s : Finset ι) (lo a hi : ι → ℤ)
    (hlo : ∀ i ∈ s, lo i ≤ a i) (hhi : ∀ i ∈ s, a i ≤ hi i) :
    (∑ i ∈ s, lo i) ≤ (∑ i ∈ s, a i) ∧
    (∑ i ∈ s, a i) ≤ (∑ i ∈ s, hi i) := by
  exact ⟨Finset.sum_le_sum hlo, Finset.sum_le_sum hhi⟩

theorem sparse_expansion_bound (d x y : ℤ) (hx : |x| ≤ 512)
    (hy : |y| ≤ 512) (hd : d = x + y) : |d| ≤ 1024 := by
  rw [hd]
  exact le_trans (abs_add_le x y) (by omega)

end MO364725.Resume.EighteenCubicPruned
