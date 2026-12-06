import Transport

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

private def neighbor (b : V → ℝ) (i : V) : ℝ :=
  ∑ j, if A i j then b j else 0

private theorem by_neighbors (a b : V → ℝ) :
    form A a b = ∑ i, a i * neighbor A b i := by
  unfold form neighbor
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : A i j <;> simp [h]

private theorem reversed (sym : ∀ i j, A i j ↔ A j i) (a b : V → ℝ) :
    form A b a = form A a b := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : A i j
  · simp [h,(sym i j).mp h,mul_comm]
  · simp [h,fun e : A j i => h ((sym j i).mp e)]

private theorem nonneg_form (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ form A a b := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  by_cases h : A i j <;> simp [h,mul_nonneg (ha i) (hb j)]

/-- Every edge touches the complement of each neighborhood in a triangle-free graph. -/
theorem neighborhood_complement_bound
    (free : ∀ i j k, A i j → A i k → ¬A j k)
    (b : V → ℝ) (hb : ∀ i, 0 ≤ b i) (i : V) :
    form A b b ≤ 2*(∑ j, b j)*((∑ j, b j)-neighbor A b i) := by
  let u (j : V) : ℝ := if A i j then 0 else b j
  have hu (j : V) : 0 ≤ u j := by by_cases h : A i j <;> simp [u,h,hb j]
  have splitmass : (∑ j, u j) + neighbor A b i = ∑ j, b j := by
    unfold neighbor
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : A i j <;> simp [u,h]
  have cut : form A b b ≤ form A u b + form A b u := by
    unfold form
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    by_cases edge : A j k
    · by_cases ij : A i j
      · by_cases ik : A i k
        · exact ((free i j k ij ik) edge).elim
        · simp [u,edge,ij,ik]
      · by_cases ik : A i k
        · simp [u,edge,ij,ik]
        · simp [u,edge,ij,ik,mul_nonneg (hb j) (hb k)]
    · simp [edge]
  have f1 := form_bound A u b hu hb
  have f2 := form_bound A b u hb hu
  have submass : (∑ j, u j) = (∑ j, b j) - neighbor A b i := by linarith only [splitmass]
  rw [submass] at f1 f2
  nlinarith only [cut,f1,f2]

/-- If the added mass is at most the surviving mass, its full ordered
increment is bounded by twice the product of those two masses. -/
theorem triangle_increment (sym : ∀ i j, A i j ↔ A j i)
    (free : ∀ i j k, A i j → A i k → ¬A j k)
    (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (small : (∑ i, b i) ≤ ∑ i, a i) :
    form A a b + form A b a + form A b b ≤ 2*(∑ i, a i)*(∑ i, b i) := by
  let d := ∑ i, b i
  have d0 : 0 ≤ d := sum_nonneg fun i _ => hb i
  have point (i : V) : a i*form A b b ≤ a i*(2*d*(d-neighbor A b i)) :=
    mul_le_mul_of_nonneg_left (neighborhood_complement_bound A free b hb i) (ha i)
  have total : (∑ i, a i) * form A b b ≤ 2*d*(d*(∑ i, a i)-form A a b) := by
    calc
      _ = ∑ i, a i * form A b b := by rw [Finset.sum_mul]
      _ ≤ ∑ i, a i * (2*d*(d-neighbor A b i)) := sum_le_sum fun i _ => point i
      _ = _ := by
        have rearr (i : V) : a i*(2*d*(d-neighbor A b i)) =
            (2*d*d)*a i - (2*d)*(a i*neighbor A b i) := by ring
        simp_rw [rearr]
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← by_neighbors A a b]
        ring
  rw [reversed A sym a b]
  change form A a b + form A a b + form A b b ≤ 2*(∑ i, a i)*d
  by_cases zero : d = 0
  · have cross := form_bound A a b ha hb
    have solid := form_bound A b b hb hb
    change form A a b ≤ (∑ i, a i)*d at cross
    change form A b b ≤ d*d at solid
    rw [zero] at cross solid ⊢
    linarith only [cross,solid]
  · have positive : 0 < d := lt_of_le_of_ne d0 (Ne.symm zero)
    have lower := mul_le_mul_of_nonneg_right small (nonneg_form A b b hb hb)
    change d*form A b b ≤ (∑ i, a i)*form A b b at lower
    by_contra h
    have bad := mul_pos positive (sub_pos.mpr (lt_of_not_ge h))
    nlinarith only [total,lower,bad]

end VegaTransport
#print axioms VegaTransport.neighborhood_complement_bound
#print axioms VegaTransport.triangle_increment
