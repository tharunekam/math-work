import RamseyPaleyPowerAlteration

namespace Erdos77ProductAlteration

/-- Elementary factorial estimate from the ascending factorial and the
sum of a binomial row. No real exponential estimates are required. -/
theorem diagonal_power_le_factorial (t : ℕ) : t^t ≤ 4^t*t.factorial := by
  calc
    _ ≤ t.ascFactorial t := Nat.pow_succ_le_ascFactorial t t
    _ = t.factorial * (t+t-1).choose t := Nat.ascFactorial_eq_factorial_mul_choose' _ _
    _ ≤ t.factorial * 2^(t+t-1) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ ≤ t.factorial * 2^(t+t) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = _ := by rw [pow_add, show (4 : ℕ) = 2*2 by decide, mul_pow]; ring

theorem choose_times_power_le (b t : ℕ) : t^t*b.choose t ≤ (4*b)^t := by
  calc
    _ ≤ (4^t*t.factorial)*b.choose t := Nat.mul_le_mul_right _ (diagonal_power_le_factorial t)
    _ = 4^t*b.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ 4^t*b^t := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

/-- Keep the binomial coefficient for the number of forbidden subblocks
while bounding only the sampling probability by a power. -/
theorem exists_block_packing_of_binomial_power {α : Type*} [DecidableEq α]
    (V : Finset α) (blocks : Finset (Finset α)) {b s h m : ℕ}
    (inside : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ b)
    (sh : s+1 ≤ h) (hn : h ≤ V.card) (mh : m ≤ h)
    (small : blocks.card*b.choose (s+1)*h^(s+1) < (h-m+1)*V.card^(s+1)) :
    ∃ S ⊆ V, m ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s := by
  apply exists_block_packing_of_sample V blocks inside sh mh
  let t := s+1
  have ratio := sample_containment_power (n := V.card) sh hn
  have cpos : 0 < V.card.choose h := Nat.choose_pos hn
  change blocks.card*b.choose t*(V.card-t).choose (h-t) < V.card.choose h*(h-m+1)
  by_contra! rev
  have contrad : (blocks.card*b.choose t*(V.card-t).choose (h-t))*V.card^t <
      (V.card.choose h*(h-m+1))*V.card^t := calc
    _ = (blocks.card*b.choose t)*((V.card-t).choose (h-t)*V.card^t) := by ring
    _ ≤ (blocks.card*b.choose t)*(V.card.choose h*h^t) := Nat.mul_le_mul_left _ ratio
    _ = V.card.choose h*(blocks.card*b.choose t*h^t) := by ring
    _ < V.card.choose h*((h-m+1)*V.card^t) := Nat.mul_lt_mul_of_pos_left small cpos
    _ = _ := by ring
  exact contrad.not_ge (Nat.mul_le_mul_right _ rev)

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.diagonal_power_le_factorial
#print axioms Erdos77ProductAlteration.choose_times_power_le
#print axioms Erdos77ProductAlteration.exists_block_packing_of_binomial_power
