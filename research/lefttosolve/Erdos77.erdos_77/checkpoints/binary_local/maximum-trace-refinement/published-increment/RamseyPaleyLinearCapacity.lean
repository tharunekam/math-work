import RamseyPaleyBinomialAlteration
import Mathlib.Tactic.Positivity

namespace Erdos77ProductAlteration

/-- The factor s is retained, within the absolute factor 64 of the tensor
upper bound. The bounds on blocks are allowed to be strict. -/
theorem nine_two_linear_lower {α : Type*} [DecidableEq α]
    (s : ℕ) (positive : 0 < s) (V : Finset α) (blocks : Finset (Finset α))
    (vertices : V.card = 9^s) (count : blocks.card ≤ 10^s)
    (inside : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ 2^s) :
    ∃ S ⊆ V, s*9^s / (64*2^s) ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s := by
  classical
  let n := 9^s
  let b := 2^s
  let t := s+1
  let m := s*n/(64*b)
  let h := 2*m
  have bp : 0 < b := by dsimp [b]; positivity
  have np : 0 < n := by dsimp [n]; positivity
  have sb : s ≤ b := (Nat.lt_two_pow_self).le
  have budget : (64*b)*m ≤ s*n := Nat.mul_div_le _ _
  have hn : h ≤ n := by
    by_contra! lt
    have price : s*n ≤ (32*b)*n := Nat.mul_le_mul_right _ (by omega)
    have over : (32*b)*n < (32*b)*h := Nat.mul_lt_mul_of_pos_left lt (by positivity)
    have eq : (32*b)*h = (64*b)*m := by dsimp [h]; ring
    exact (price.trans_lt over).not_ge (eq ▸ budget)
  have mh : m ≤ h := by dsimp [h]; omega
  by_cases enough : t ≤ h
  · have s2 : 2 ≤ s := by
      by_contra! hs
      have one : s = 1 := by omega
      subst s
      change (2 : ℕ) ≤ 2 * (1*9^1/(64*2^1)) at enough
      omega
    have price : 10^s*(64*b) ≤ 8^t*(s*n) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le s2
      dsimp [b,n,t]
      have comp : 20^j ≤ 72^j := Nat.pow_le_pow_left (by decide) j
      calc
        _ = 25600*20^j := by rw [show 20=(10:ℕ)*2 by decide, mul_pow]; simp only [pow_add]; ring
        _ ≤ 25600*72^j := Nat.mul_le_mul_left _ comp
        _ ≤ (2+j)*41472*72^j := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [show 72=(8:ℕ)*9 by decide, mul_pow]; simp only [pow_add]; ring
    have next : s*n < (64*b)*(m+1) := Nat.lt_mul_div_succ _ (by positivity)
    have pay : 10^s < (m+1)*8^t := by
      have large : 10^s*(64*b) < ((m+1)*8^t)*(64*b) := calc
        _ ≤ 8^t*(s*n) := price
        _ < 8^t*((64*b)*(m+1)) := Nat.mul_lt_mul_of_pos_left next (by positivity)
        _ = _ := by ring
      by_contra! rev
      exact large.not_ge (Nat.mul_le_mul_right _ rev)
    have scaled : 8*(4*b*h) ≤ t*n := by
      calc
        _ = (64*b)*m := by dsimp [h]; ring
        _ ≤ s*n := budget
        _ ≤ _ := Nat.mul_le_mul_right n (Nat.le_succ s)
    have cert : (8*t)^t*(blocks.card*b.choose t*h^t) < (8*t)^t*((m+1)*n^t) := by
      calc
        _ = (blocks.card*8^t*h^t)*(t^t*b.choose t) := by rw [mul_pow]; ring
        _ ≤ (blocks.card*8^t*h^t)*(4*b)^t :=
          Nat.mul_le_mul_left _ (choose_times_power_le b t)
        _ = blocks.card*(8*(4*b*h))^t := by simp only [mul_pow]; ring
        _ ≤ 10^s*(t*n)^t := Nat.mul_le_mul count (Nat.pow_le_pow_left scaled t)
        _ < ((m+1)*8^t)*(t*n)^t :=
          Nat.mul_lt_mul_of_pos_right pay (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos s) np))
        _ = _ := by simp only [mul_pow]; ring
    apply exists_block_packing_of_binomial_power V blocks inside enough (vertices ▸ hn) mh
    rw [vertices, show h-m+1 = m+1 by dsimp [h]; omega]
    by_contra! rev
    exact cert.not_ge (Nat.mul_le_mul_left _ rev)
  · obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq (vertices ▸ (mh.trans hn))
    refine ⟨S, sub, card.ge, ?_⟩
    intro B _
    have small : m ≤ s := by dsimp [t] at enough; omega
    exact (Finset.card_le_card (Finset.inter_subset_left : S ∩ B ⊆ S)).trans (card ▸ small)

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.nine_two_linear_lower
