import WeightedBlockers

open Finset

namespace Erdos19Packing

/-- The weighted budget for a minimum line bounds the number of mobile
blockers exceeding twice the minimum size minus two. -/
theorem capped_mobile_count {n t : ℕ} (T S : Finset (Finset (Fin n)))
    (hr : 2 ≤ t) (ht : t ≤ n) (rank : ∀ A ∈ T, t ≤ A.card)
    (sub : S ⊆ T) (many : 2 * n ≤ S.card + T.card)
    (budget : (∑ A ∈ T, (A.card - 1)) ≤ t * (n - t)) :
    (t - 2) * n + t * t ≤ (t - 1) * (S.filter fun A => A.card ≤ 2 * t - 2).card := by
  classical
  let L := S.filter fun A => ¬ A.card ≤ 2 * t - 2
  have countL : (∑ A ∈ T, if A ∈ L then t - 1 else 0) = (t - 1) * L.card := by
    rw [← sum_filter]
    have heq : T.filter (· ∈ L) = L := by
      ext A
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub (mem_filter.mp h).1, h⟩⟩
    simp [heq, Nat.mul_comm]
  have capacity : (t - 1) * T.card + (t - 1) * L.card ≤ t * (n - t) := calc
    _ = ∑ A ∈ T, ((t - 1) + if A ∈ L then t - 1 else 0) := by
      rw [sum_add_distrib, countL]
      simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ T, (A.card - 1) := by
      apply sum_le_sum
      intro A ha
      have lower := rank A ha
      by_cases hl : A ∈ L
      · have large : ¬ A.card ≤ 2 * t - 2 := (mem_filter.mp hl).2
        simp only [if_pos hl]
        omega
      · simp only [if_neg hl, Nat.add_zero]
        omega
    _ ≤ _ := budget
  have split := S.card_filter_add_card_filter_not (fun A => A.card ≤ 2 * t - 2)
  change (S.filter fun A => A.card ≤ 2 * t - 2).card + L.card = S.card at split
  have splitMul : (t - 1) * (S.filter fun A => A.card ≤ 2 * t - 2).card +
      (t - 1) * L.card = (t - 1) * S.card := by
    rw [← Nat.mul_add, split]
  have scale := Nat.mul_le_mul_left (t - 1) many
  rw [Nat.mul_add] at scale
  have twice : (t - 1) * (2 * n) = (t - 2) * n + t * n := by
    rw [← Nat.add_mul, ← Nat.mul_assoc, show (t - 1) * 2 = t - 2 + t by omega]
  have room : t * (n - t) + t * t = t * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  omega

end Erdos19Packing
