module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A bound on prime-cofactor deductions at residue 17 modulo 29. -/

@[expose] public section

namespace W13Mod29Limit

/-- Every divisor or its complement lies among the first B positive integers. -/
theorem card_divisors_le_twice_cutoff {m B : ℕ}
    (hm : 0 < m) (hcut : m < (B+1)*(B+1)) :
    m.divisors.card ≤ 2*B := by
  let A := Finset.Icc 1 B
  let E := A.image fun d => m/d
  have sub : m.divisors ⊆ A ∪ E := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    by_cases h : d ≤ B
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos,h⟩)
    have hqpos : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm hdv) hdpos
    have hq : m/d ≤ B := by
      by_contra! bad
      have hprod := Nat.mul_le_mul (show B+1 ≤ d by omega) (show B+1 ≤ m/d by omega)
      rw [Nat.mul_div_cancel' hdv] at hprod
      omega
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨m/d, Finset.mem_Icc.mpr ⟨hqpos,hq⟩,
      Nat.div_div_self hdv hm.ne'⟩
  have hcard : A.card = B := by simp [A]
  have he : E.card ≤ A.card := Finset.card_image_le
  have hu := Finset.card_union_le A E
  have hs := Finset.card_le_card sub
  omega

/-- Beyond 255 even eight times the divisor count is no larger than the shift. -/
theorem eight_card_le_self_of_large {k : ℕ} (hk : 256 ≤ k) :
    8*k.divisors.card ≤ k := by
  let B := k/16
  have hB : 16 ≤ B := by dsimp [B]; omega
  have hs : 16*(B+1) ≤ (B+1)*(B+1) :=
    Nat.mul_le_mul_right (B+1) (by omega)
  have hkB : k < 16*(B+1) := by dsimp [B]; omega
  have h := card_divisors_le_twice_cutoff (show 0 < k by omega) (hkB.trans_le hs)
  dsimp [B] at h
  omega

/-- The remaining offsets in this class below 256 also fail the strict threshold. -/
theorem eight_card_le_budget_of_mod29 {k : ℕ} (hk : k%29 = 17) :
    8*k.divisors.card ≤ k+2 := by
  by_cases hlarge : 256 ≤ k
  · have h := eight_card_le_self_of_large hlarge
    omega
  have cases : k=17 ∨ k=46 ∨ k=75 ∨ k=104 ∨ k=133 ∨ k=162 ∨
      k=191 ∨ k=220 ∨ k=249 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For every possible wheel base d dividing k, adjoining the new prime 29
cannot meet even the four-divisor composite margin at a shift k=17 mod 29. -/
theorem four_card_adjoined_le_budget {k d : ℕ}
    (hk : k%29=17) (hd : d ∣ k) :
    4*(29*d).divisors.card ≤ k+2 := by
  have hpos : k ≠ 0 := by omega
  have hcop : Nat.Coprime 29 d := by
    apply (show Nat.Prime 29 by decide).coprime_iff_not_dvd.mpr
    intro h
    have hzero := Nat.mod_eq_zero_of_dvd (h.trans hd)
    omega
  have hsub := Finset.card_le_card (Nat.divisors_subset_of_dvd hpos hd)
  have h := eight_card_le_budget_of_mod29 hk
  rw [hcop.card_divisors_mul, show (29:ℕ).divisors.card=2 by decide]
  omega

#print axioms card_divisors_le_twice_cutoff
#print axioms eight_card_le_self_of_large
#print axioms eight_card_le_budget_of_mod29
#print axioms four_card_adjoined_le_budget

end W13Mod29Limit
