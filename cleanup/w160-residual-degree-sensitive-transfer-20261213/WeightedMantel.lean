import DegreeTransfer

namespace W160DegreeTransfer
open scoped BigOperators

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

/-- Adjacent vertices have disjoint neighborhoods in a triangle-free graph. -/
theorem adjacent_degree_sum (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (t : V → ℝ) (ht : ∀ i, 0 ≤ t i) (i j : V) (hij : R i j) :
    degree R t i + degree R t j ≤ ∑ k, t k := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases hi : R i k
  · have hj := triangle i j k hij hi
    simp [hi, hj]
  · by_cases hj : R j k
    · simp [hi, hj]
    · simp [hi, hj, ht k]

private theorem degree_le_mass (t : V → ℝ) (ht : ∀ i, 0 ≤ t i) (i : V) :
    degree R t i ≤ ∑ j, t j := by
  unfold degree
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact ht j

/-- Weighted Mantel, proved by summing the adjacent-degree inequalities and
the nonnegative weighted variance about half the total mass. -/
theorem weighted_mantel (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (t : V → ℝ) (ht : ∀ i, 0 ≤ t i) :
    B R t t ≤ (∑ i, t i)^2/2 := by
  let m : ℝ := ∑ i, t i
  let e : ℝ := B R t t
  let Z : ℝ := ∑ i, t i * (degree R t i)^2
  let A : ℝ := ∑ i, ∑ j, if R i j then t i * t j * degree R t i else 0
  let C : ℝ := ∑ i, ∑ j, if R i j then t i * t j * degree R t j else 0
  have hA : A = Z := by
    dsimp only [A, Z]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, (t i * degree R t i) * (if R i j then t j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        rw [← Finset.mul_sum]
        change t i * degree R t i * degree R t i = _
        ring
  have hC : C = A := by
    dsimp only [C, A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j
    · rw [if_pos ((symm i j).mp h), if_pos h]
      ring
    · rw [if_neg (fun h' => h ((symm i j).mpr h')), if_neg h]
  have hAC : (∑ i, ∑ j, if R i j then
      t i * t j * (degree R t i + degree R t j) else 0) = A + C := by
    dsimp only [A, C]
    have h (i j : V) :
        (if R i j then t i * t j * (degree R t i + degree R t j) else 0) =
        (if R i j then t i * t j * degree R t i else 0) +
        (if R i j then t i * t j * degree R t j else 0) := by
      split_ifs <;> ring
    simp_rw [h, Finset.sum_add_distrib]
  have hterm (i j : V) :
      (if R i j then t i * t j * (degree R t i + degree R t j) else 0) ≤
        m * (if R i j then t i * t j else 0) := by
    by_cases h : R i j
    · rw [if_pos h, if_pos h, mul_comm m]
      exact mul_le_mul_of_nonneg_left (adjacent_degree_sum R triangle t ht i j h)
        (mul_nonneg (ht i) (ht j))
    · simp [h]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => hterm i j))
  rw [hAC, hC, hA] at hsum
  simp only [← Finset.mul_sum] at hsum
  change Z + Z ≤ m * e at hsum
  have hvar : 0 ≤ ∑ i, t i * (degree R t i - m/2)^2 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (ht i) (sq_nonneg _)
  have hvareq : (∑ i, t i * (degree R t i - m/2)^2) =
      Z - m * e + m^3/4 := by
    have h (i : V) : t i * (degree R t i - m/2)^2 =
        t i * (degree R t i)^2 - m * (t i * degree R t i) +
          (m^2/4) * t i := by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← B_degree R t t]
    change Z - m * e + (m^2/4) * m = _
    ring
  rw [hvareq] at hvar
  change e ≤ m^2/2
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => ht i
  by_cases hm0 : m = 0
  · have he := B_upper R t t m ht (degree_le_mass R t ht)
    change e ≤ m * m at he
    simpa [hm0] using he
  · have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    by_contra! h
    have hp := mul_pos hmp (sub_pos.mpr h)
    nlinarith only [hp, hsum, hvar]

theorem reference_spread_triangle_free (symm : ∀ i j, R i j ↔ R j i)
    (triangle : ∀ i j k, R i j → R i k → ¬ R j k)
    (t a b : V → ℝ) (M L d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hma : (∑ i, a i) = d) (hmb : (∑ i, b i) = d)
    (hM : ∀ i, degree R t i ≤ M) (hL : ∀ i, 0 < a i → L ≤ degree R t i) :
    B R (fun i => t i - a i + b i) (fun i => t i - a i + b i) ≤
      B R t t + 2 * (M - L) * d + d^2 := by
  have hqa := weighted_mantel R symm triangle a ha
  have hqb := weighted_mantel R symm triangle b hb
  rw [hma] at hqa
  rw [hmb] at hqb
  exact reference_spread R symm t a b M L d ha hb hma hmb hM hL hqa hqb

end W160DegreeTransfer
