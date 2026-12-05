import W34DenseEnergy
import W34PackingVectors

/-! # Mean absolute differences of the actual labels and a shifted residual -/

open scoped BigOperators
open W34PackingVectors W34DenseEnergy

namespace W34PairAverages

noncomputable def total (A : Finset ℕ) (t : ℤ) : ℝ :=
  ∑ p ∈ A ×ˢ A, |(residual t p:ℝ)|

theorem total_eq (A : Finset ℕ) (t : ℤ) :
    total A t = ∑ i ∈ A, ∑ j ∈ A, |(j:ℝ)-(i:ℝ)+(t:ℝ)| := by
  simp only [total,Finset.sum_product,W34DenseEnergy.residual,Int.cast_add,Int.cast_sub,Int.cast_natCast]

theorem sum_shift (A : Finset ℕ) (t : ℤ) :
    (∑ i ∈ A, ∑ j ∈ A, ((j:ℝ)-(i:ℝ)+(t:ℝ))) = (A.card:ℝ)^2*(t:ℝ) := by
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem card_sq_mul_abs_shift_le (A : Finset ℕ) (t : ℤ) :
    (A.card:ℝ)^2*|(t:ℝ)| ≤ total A t := by
  rw [total_eq]
  calc
    _ = |(A.card:ℝ)^2*(t:ℝ)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (A.card:ℝ))]
    _ = |∑ i ∈ A, ∑ j ∈ A, ((j:ℝ)-(i:ℝ)+(t:ℝ))| := by rw [sum_shift]
    _ ≤ ∑ i ∈ A, |∑ j ∈ A, ((j:ℝ)-(i:ℝ)+(t:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)

theorem abs_pair_triangle (x y t : ℝ) :
    2*|x-y| ≤ |y-x+t|+|x-y+t| := by
  have he : 2*(x-y) = (x-y+t)-(y-x+t) := by ring
  calc
    _ = |2*(x-y)| := by norm_num [abs_mul]
    _ = |(x-y+t)-(y-x+t)| := by rw [he]
    _ ≤ |x-y+t|+|y-x+t| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (x-y+t) 0 (y-x+t)
    _ = _ := add_comm _ _

theorem sum_abs_pairs_le_total (A : Finset ℕ) (t : ℤ) :
    (∑ i ∈ A, ∑ j ∈ A, |(i:ℝ)-(j:ℝ)|) ≤ total A t := by
  have h := Finset.sum_le_sum (s:=A) (fun i _ => Finset.sum_le_sum (s:=A)
    (fun j _ => abs_pair_triangle (i:ℝ) (j:ℝ) (t:ℝ)))
  have hcomm : (∑ i ∈ A, ∑ j ∈ A, |(i:ℝ)-(j:ℝ)+(t:ℝ)|) =
      ∑ i ∈ A, ∑ j ∈ A, |(j:ℝ)-(i:ℝ)+(t:ℝ)| := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [hcomm] at h
  rw [total_eq]
  linarith only [h]

theorem card_mul_sum_abs_centered_le {A : Finset ℕ} (hk : 0 < A.card) (t : ℤ) :
    (A.card:ℝ)*(∑ i ∈ A, |centeredLabel A i|) ≤ total A t := by
  have hk' : (A.card:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hpoint (i : ℕ) : (A.card:ℝ)*|centeredLabel A i| ≤
      ∑ j ∈ A, |(i:ℝ)-(j:ℝ)| := by
    have he : (A.card:ℝ)*centeredLabel A i = ∑ j ∈ A, ((i:ℝ)-(j:ℝ)) := by
      simp only [centeredLabel,meanLabel,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp [hk'] <;> ring
    calc
      _ = |(A.card:ℝ)*centeredLabel A i| := by rw [abs_mul,abs_of_nonneg (show 0 ≤ (A.card:ℝ) by positivity)]
      _ = |∑ j ∈ A, ((i:ℝ)-(j:ℝ))| := by rw [he]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  calc
    _ = ∑ i ∈ A, (A.card:ℝ)*|centeredLabel A i| := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, |(i:ℝ)-(j:ℝ)| := Finset.sum_le_sum (fun i _ => hpoint i)
    _ ≤ _ := sum_abs_pairs_le_total A t

end W34PairAverages
