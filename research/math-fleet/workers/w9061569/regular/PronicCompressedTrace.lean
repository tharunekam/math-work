import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Nonnegative block indicators have nonnegative compressed quadratic trace. -/
theorem compressed_trace_nonnegative
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : ι → ι → ℝ) (b : κ → ι → ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (hb : ∀ c i, 0 ≤ b c i) :
    0 ≤ ∑ c, ∑ i, ∑ j, b c i * Q i j * b c j := by
  exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hb c i) (hQ i j)) (hb c j)

/-- Scalar spectral accounting for a compression. -/
theorem compressed_trace_budget
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam w : ι → ℝ) (sm z : κ → ℝ) (B ε δ m : ℝ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hL : ∀ i, -B ≤ lam i)
    (hw : ∀ i, 0 ≤ 1 - w i ∧ 1 - w i ≤ δ)
    (hM : ∀ j, sm j ≤ ε)
    (hz : ∀ j, 0 ≤ z j)
    (hm : ∑ j, z j ≤ m)
    (ht : 0 ≤ (∑ i, lam i * w i) + (∑ j, sm j * z j)) :
    -(Fintype.card ι : ℝ) * (B * δ) - ε * m ≤ ∑ i, lam i := by
  have hbig : (∑ i, lam i * w i) ≤ ∑ i, (lam i + B * δ) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := hw i
    nlinarith [mul_nonneg (show 0 ≤ lam i + B by linarith [hL i]) hi.1,
      mul_nonneg hB (show 0 ≤ δ - (1 - w i) by linarith [hi.2])]
  rw [Finset.sum_add_distrib] at hbig
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbig
  have hsmall : (∑ j, sm j * z j) ≤ ε * m := by
    calc
      (∑ j, sm j * z j) ≤ ∑ j, ε * z j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM j) (hz j)
      _ = ε * ∑ j, z j := by rw [Finset.mul_sum]
      _ ≤ ε * m := mul_le_mul_of_nonneg_left hm hε
  linarith

/-- Two upper bounds on the squared mass of normalized positive and negative modes. -/
theorem compressed_trace_square_budgets
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (n : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hn : ∀ j, 0 ≤ n j ∧ n j ≤ 3/2)
    (ht : (∑ j, n j) ≤ 3/2 + ∑ i, p i) :
    ((∑ i, p i ^ 2) + ∑ j, n j ^ 2 ≤ 9/4 + (5/2)*(Fintype.card ι : ℝ)) ∧
    ((∑ i, p i ^ 2) + ∑ j, n j ^ 2 ≤ (Fintype.card ι : ℝ) + (9/4)*(Fintype.card κ : ℝ)) := by
  have hp1 : (∑ i, p i ^ 2) ≤ ∑ i, p i := by
    apply Finset.sum_le_sum
    intro i _
    have hi := hp i
    nlinarith [mul_nonneg hi.1 (show 0 ≤ 1 - p i by linarith [hi.2])]
  have hp2 : (∑ i, p i) ≤ (Fintype.card ι : ℝ) := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => (hp i).2)
  have hn1 : (∑ j, n j ^ 2) ≤ (3/2) * ∑ j, n j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj := hn j
    nlinarith [mul_nonneg hj.1 (show 0 ≤ 3/2 - n j by linarith [hj.2])]
  have hn2 : (∑ j, n j ^ 2) ≤ ∑ _j : κ, (9/4 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hj := hn j
    nlinarith [mul_nonneg (show 0 ≤ 3/2 - n j by linarith [hj.2])
      (show 0 ≤ 3/2 + n j by linarith [hj.1])]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn2
  constructor <;> linarith

/-- If there is one positive mode in rank three, the two negative magnitudes
have this sharper square cap. -/
theorem compressed_trace_two_negative_cap
    (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 3/2) (hy : 0 ≤ y ∧ y ≤ 3/2)
    (hs : x + y ≤ 5/2) : x^2 + y^2 ≤ 13/4 := by
  by_cases hx1 : x ≤ 1
  · nlinarith [mul_nonneg hx.1 (show 0 ≤ 1 - x by linarith),
      mul_nonneg (show 0 ≤ 3/2 - y by linarith [hy.2])
        (show 0 ≤ 3/2 + y by linarith [hy.1])]
  by_cases hy1 : y ≤ 1
  · nlinarith [mul_nonneg hy.1 (show 0 ≤ 1 - y by linarith),
      mul_nonneg (show 0 ≤ 3/2 - x by linarith [hx.2])
        (show 0 ≤ 3/2 + x by linarith [hx.1])]
  · nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith)
        (show 0 ≤ 3/2 - x by linarith [hx.2]),
      mul_nonneg (show 0 ≤ y - 1 by linarith)
        (show 0 ≤ 3/2 - y by linarith [hy.2])]

theorem compressed_trace_rank_four
    (p n : ℕ) (S : ℝ) (h : p + n ≤ 4)
    (h₁ : S ≤ 9/4 + (5/2)*(p : ℝ)) (h₂ : S ≤ (p : ℝ) + (9/4)*(n : ℝ)) :
    S ≤ 13/2 := by
  have hc : (p : ℝ) + (n : ℝ) ≤ 4 := by exact_mod_cast h
  by_cases hp : p ≤ 1
  · have hp' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    linarith
  · have hp' : (2 : ℝ) ≤ (p : ℝ) := by
      have : 2 ≤ p := by omega
      exact_mod_cast this
    linarith

theorem compressed_trace_rank_five
    (p n : ℕ) (S : ℝ) (h : p + n ≤ 5)
    (h₁ : S ≤ 9/4 + (5/2)*(p : ℝ)) (h₂ : S ≤ (p : ℝ) + (9/4)*(n : ℝ)) :
    S ≤ 15/2 := by
  have hc : (p : ℝ) + (n : ℝ) ≤ 5 := by exact_mod_cast h
  by_cases hp : p ≤ 2
  · have hp' : (p : ℝ) ≤ 2 := by exact_mod_cast hp
    linarith
  · have hp' : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by omega
      exact_mod_cast this
    linarith

/-- A surviving rank-three shift-two profile with exactly one positive
normalized exceptional mode must have that mode near the positive cap. -/
theorem compressed_trace_one_positive_near_one
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : 15/4 ≤ x^2 + y^2 + z^2)
    (hc : x^3 + y^3 ≤ z^3 + 19/8) :
    97/100 < z := by
  by_contra! hz'
  have hx' : 0 ≤ (x - 6/5)^2 * (x + 3/5) := mul_nonneg (sq_nonneg _) (by linarith)
  have hy' : 0 ≤ (y - 6/5)^2 * (y + 3/5) := mul_nonneg (sq_nonneg _) (by linarith)
  have hz2 : z^2 ≤ (97/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 97/100-z by linarith) (show 0 ≤ 97/100+z by linarith)]
  have hz3 : z^3 ≤ (97/100 : ℝ)^3 := by
    nlinarith [mul_nonneg hz (show 0 ≤ (97/100 : ℝ)^2-z^2 by linarith),
      mul_nonneg (show 0 ≤ (97/100 : ℝ)^2 by positivity) (show 0 ≤ 97/100-z by linarith)]
  nlinarith

#print axioms Erdos552.compressed_trace_nonnegative
#print axioms Erdos552.compressed_trace_budget
#print axioms Erdos552.compressed_trace_square_budgets
#print axioms Erdos552.compressed_trace_two_negative_cap
#print axioms Erdos552.compressed_trace_rank_four
#print axioms Erdos552.compressed_trace_rank_five
#print axioms Erdos552.compressed_trace_one_positive_near_one

end Erdos552
