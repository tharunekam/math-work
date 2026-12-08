import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace E138Regularity.GowersIndicatorTransfer

private theorem remove_positive_factor {a b c : ℕ} (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  by_contra! contra
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left contra hc)

/-- The original success fraction decreases after each prescribed success. -/
theorem desc_factorial_without_replacement {t q : ℕ} (ht : t ≤ q) (j : ℕ) :
    t.descFactorial j * q^j ≤ q.descFactorial j * t^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : (t-j)*q ≤ (q-j)*t := by
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm t q]
      have mono := Nat.mul_le_mul_left j ht
      omega
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    calc
      _ = ((t-j)*q)*(t.descFactorial j*q^j) := by ring
      _ ≤ ((q-j)*t)*(q.descFactorial j*t^j) := Nat.mul_le_mul step ih
      _ = _ := by ring

theorem choose_without_replacement {t q : ℕ} (ht : t ≤ q) (j : ℕ) :
    t.choose j * q^j ≤ q.choose j * t^j := by
  have h := desc_factorial_without_replacement ht j
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  apply remove_positive_factor (Nat.factorial_pos j)
  simpa only [Nat.mul_assoc] using h

/-- Actual all-hit count among fixed-size subsets, in denominator-free form. -/
theorem original_uniform_subset_all_hits {α : Type*} [DecidableEq α]
    (O J : Finset α) (inside : J ⊆ O) (t : ℕ) (ht : t ≤ O.card) :
    ((O.powersetCard t).filter (J ⊆ ·)).card * O.card^J.card ≤
      (O.powersetCard t).card * t^J.card := by
  by_cases hj : J.card ≤ t
  · rw [Finset.card_filter_powersetCard_subset J O t inside hj,Finset.card_powersetCard]
    have pos := Nat.choose_pos (Finset.card_le_card inside)
    apply remove_positive_factor pos
    calc
      _ = (O.card.choose J.card * (O.card-J.card).choose (t-J.card))*O.card^J.card := by ring
      _ = (O.card.choose t * t.choose J.card)*O.card^J.card := by
        rw [← Nat.choose_mul (n := O.card) hj]
      _ ≤ O.card.choose t*(O.card.choose J.card*t^J.card) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_without_replacement ht J.card)
      _ = _ := by ring
  · have empty : (O.powersetCard t).filter (J ⊆ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro U member contains
      have size := (Finset.mem_powersetCard.mp member).2
      exact hj (size ▸ Finset.card_le_card contains)
    simp [empty]

end E138Regularity.GowersIndicatorTransfer
