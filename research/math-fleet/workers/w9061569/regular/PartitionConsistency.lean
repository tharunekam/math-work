import Mathlib

namespace Erdos552

theorem partition_row_split {ι : Type*} (s : Finset ι) (h : ι → ℝ) (m : ℝ)
    (hz : (∑ i ∈ s, (h i-m)) = 0) :
    (∑ i ∈ s, (h i)^2) = (s.card : ℝ)*m^2 + ∑ i ∈ s, (h i-m)^2 := by
  have hh : ∀ i ∈ s, (h i)^2 = (h i-m)^2+2*m*(h i-m)+m^2 := by
    intro i hi
    ring
  calc
    (∑ i ∈ s, (h i)^2) =
        ∑ i ∈ s, ((h i-m)^2+2*m*(h i-m)+m^2) := Finset.sum_congr rfl hh
    _ = (s.card : ℝ)*m^2 + ∑ i ∈ s, (h i-m)^2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      ring

theorem partition_matrix_split {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (h : ι → κ → ℝ) (m : ι → ℝ)
    (hz : ∀ i ∈ s, (∑ j ∈ t, (h i j-m i)) = 0) :
    (∑ i ∈ s, ∑ j ∈ t, (h i j)^2) =
      (t.card : ℝ)*(∑ i ∈ s, (m i)^2) + ∑ i ∈ s, ∑ j ∈ t, (h i j-m i)^2 := by
  calc
    (∑ i ∈ s, ∑ j ∈ t, (h i j)^2) =
        ∑ i ∈ s, ((t.card : ℝ)*(m i)^2+∑ j ∈ t, (h i j-m i)^2) :=
      Finset.sum_congr rfl (fun i hi => partition_row_split t (h i) (m i) (hz i hi))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem partition_regular_template_cancel {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x : ι → κ → ℝ) (m : ι → ℝ) (r : ℝ)
    (hr : ∀ i ∈ s, (∑ j ∈ t, x i j) = r)
    (hm : (∑ i ∈ s, m i) = 0) :
    (∑ i ∈ s, ∑ j ∈ t, x i j*m i) = 0 := by
  calc
    (∑ i ∈ s, ∑ j ∈ t, x i j*m i) =
        ∑ i ∈ s, ((∑ j ∈ t, x i j)*m i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
    _ = ∑ i ∈ s, r*m i := Finset.sum_congr rfl (fun i hi => by rw [hr i hi])
    _ = 0 := by rw [← Finset.mul_sum, hm, mul_zero]

theorem partition_additive_debit (old actual row resid gap norm δ : ℝ)
    (h1 : old+row+resid ≤ actual)
    (h2 : 2*δ*gap-δ^2*norm ≤ resid)
    (hn : 0 < norm) (hd : δ=gap/norm) :
    old+row+gap^2/norm ≤ actual := by
  subst δ
  have he : 2*(gap/norm)*gap-(gap/norm)^2*norm=gap^2/norm := by
    field_simp
    <;> ring
  linarith only [h1,h2,he]

end Erdos552

#print axioms Erdos552.partition_row_split
#print axioms Erdos552.partition_matrix_split
#print axioms Erdos552.partition_regular_template_cancel
#print axioms Erdos552.partition_additive_debit
