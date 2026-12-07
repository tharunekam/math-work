import RamseyPaleyPowerAlteration
import Mathlib.Tactic.Positivity

namespace Erdos77ProductAlteration

/-- The ten supports, two points per support and nine available points
give the same exponential base as the 9/2 fractional cover after tensoring. -/
theorem nine_two_capacity_lower {α : Type*} [DecidableEq α]
    (s : ℕ) (positive : 0 < s) (V : Finset α) (blocks : Finset (Finset α))
    (vertices : V.card = 9^s) (count : blocks.card ≤ 10^s)
    (inside : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ 2^s) :
    ∃ S ⊆ V, 9^s / (16*2^s) ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s := by
  classical
  let m := 9^s / (16*2^s)
  let h := 2*m
  have mV : m ≤ V.card := vertices ▸ Nat.div_le_self _ _
  have mh : m ≤ h := by dsimp [h]; omega
  by_cases enough : s+1 ≤ h
  · have bpos : 0 < 2^s := by positivity
    have upper : (16*2^s)*m ≤ 9^s := Nat.mul_div_le _ _
    have scaled : 8*(2^s*h) ≤ 9^s := by
      calc
        _ = (16*2^s)*m := by dsimp [h]; ring
        _ ≤ _ := upper
    have hn : h ≤ V.card := by
      rw [vertices]
      have small : 2 ≤ 16*2^s := by omega
      exact (Nat.mul_le_mul_right m small).trans upper
    have next : 9^s < (16*2^s)*(m+1) :=
      Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) bpos)
    have price : 10^s*(16*2^s) ≤ 8^(s+1)*9^s := by
      calc
        _ = 16*(10*2)^s := by rw [mul_pow]; ring
        _ ≤ 8*(8*9)^s := by
          cases s with
          | zero => omega
          | succ j =>
            calc
              _ = 320*20^j := by rw [pow_succ]; ring
              _ ≤ 320*72^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
              _ ≤ 576*72^j := Nat.mul_le_mul_right _ (by decide)
              _ = _ := by rw [pow_succ]; ring
        _ = _ := by rw [pow_succ, mul_pow]; ring
    have pay : 10^s < (m+1)*8^(s+1) := by
      have total : 10^s*(16*2^s) < ((m+1)*8^(s+1))*(16*2^s) := calc
        _ ≤ 8^(s+1)*9^s := price
        _ < 8^(s+1)*((16*2^s)*(m+1)) := Nat.mul_lt_mul_of_pos_left next (by positivity)
        _ = _ := by ring
      by_contra! rev
      exact total.not_ge (Nat.mul_le_mul_right _ rev)
    apply exists_block_packing_of_power V blocks inside enough hn mh
    have num : 8^(s+1)*(blocks.card*(2^s*h)^(s+1)) <
        8^(s+1)*((m+1)*(9^s)^(s+1)) := calc
      _ = blocks.card*(8*(2^s*h))^(s+1) := by rw [mul_pow]; ring
      _ ≤ 10^s*(9^s)^(s+1) := Nat.mul_le_mul count (Nat.pow_le_pow_left scaled _)
      _ < ((m+1)*8^(s+1))*(9^s)^(s+1) := Nat.mul_lt_mul_of_pos_right pay (by positivity)
      _ = _ := by ring
    rw [vertices, show h-m+1 = m+1 by dsimp [h]; omega]
    by_contra! rev
    exact num.not_ge (Nat.mul_le_mul_left _ rev)
  · obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq mV
    refine ⟨S, sub, card.ge, ?_⟩
    intro B _
    have small : m ≤ s := by omega
    exact (Finset.card_le_card (Finset.inter_subset_left : S ∩ B ⊆ S)).trans (card ▸ small)

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.nine_two_capacity_lower
