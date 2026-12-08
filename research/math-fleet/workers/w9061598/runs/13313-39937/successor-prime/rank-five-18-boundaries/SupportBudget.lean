import Mathlib

namespace E1052.SupportBudget

/-- Removing finitely many nonnegative factors bounded above by one costs at
most the sum of their individual deficits. -/
theorem product_deficit {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 ∧ 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · calc
        f a * ∏ i ∈ s, f i ≤ f a * 1 := mul_le_mul_of_nonneg_left ih.1 (hf a).1
        _ ≤ 1 := by simpa using (hf a).2
    · have h := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr (hf a).2)
      linarith [ih.2, show (1 - f a) * (∏ i ∈ s, f i) =
        (∏ i ∈ s, f i) - f a * (∏ i ∈ s, f i) by ring]

/-- The number of remaining prime divisors bounds the abundance still
available beyond a specified lower cutoff. Primality is unnecessary. -/
theorem reciprocal_budget (s : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hmin : ∀ q ∈ s, m ≤ q) :
    1 - ∏ q ∈ s, ((q : ℚ) / (q + 1)) ≤ (s.card : ℚ) / m := by
  let f : ℕ → ℚ := fun q => (q : ℚ) / (q + 1)
  have hf (q : ℕ) : 0 ≤ f q ∧ f q ≤ 1 := by
    have hpos : 0 < (q : ℚ) + 1 := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg q) hpos.le, (div_le_one hpos).2 (by linarith)⟩
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  calc
    1 - ∏ q ∈ s, ((q : ℚ) / (q + 1)) ≤ ∑ q ∈ s, (1 - f q) := (product_deficit s f hf).2
    _ ≤ ∑ _q ∈ s, (1 / (m : ℚ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hpos : 0 < (q : ℚ) + 1 := by positivity
      have hmq : (m : ℚ) ≤ q := by exact_mod_cast hmin q hq
      calc
        1 - f q = 1 / ((q : ℚ) + 1) := by
          dsimp [f]
          field_simp [hpos.ne'] <;> ring
        _ ≤ 1 / (m : ℚ) := (div_le_div_iff₀ hpos hm').2 (by linarith)
    _ = (s.card : ℚ) / m := by simp [div_eq_mul_inv]

/-- A reciprocal deficit exceeding the entire remaining support budget
forces an actual member of the support below the cutoff. -/
theorem exists_lt_of_deficit (s : Finset ℕ) {k m : ℕ} {d : ℚ}
    (hm : 0 < m) (hk : s.card ≤ k)
    (hd : d ≤ 1 - ∏ q ∈ s, ((q : ℚ) / (q + 1))) (hgap : (k : ℚ) / m < d) :
    ∃ q ∈ s, q < m := by
  by_contra h
  have hmin : ∀ q ∈ s, m ≤ q := fun q hq =>
    le_of_not_gt (fun hq' => h ⟨q, hq, hq'⟩)
  have card : (s.card : ℚ) ≤ k := by exact_mod_cast hk
  have hm' : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  exact (not_lt_of_ge ((hd.trans (reciprocal_budget s m hm hmin)).trans
    (div_le_div_of_nonneg_right card hm'))) hgap

end E1052.SupportBudget
