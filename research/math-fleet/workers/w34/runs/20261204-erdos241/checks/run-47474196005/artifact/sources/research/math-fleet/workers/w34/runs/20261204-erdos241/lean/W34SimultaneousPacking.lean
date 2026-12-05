import Mathlib

/-! # Finite packing from uniformly counted rows of a simultaneous splitting ensemble -/

namespace W34SimultaneousPacking

open Finset

theorem count_rows {α β : Type*} (R : Finset α) (T : Finset β)
    (marked : α → β → Prop) [∀ i t, Decidable (marked i t)]
    (unique : ∀ t ∈ T, ∀ i ∈ R, ∀ j ∈ R, marked i t → marked j t → i = j) :
    (∑ i ∈ R, (T.filter (marked i)).card) ≤ T.card := by
  classical
  have each (t : β) (ht : t ∈ T) : (R.filter (fun i => marked i t)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact unique t ht i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc
    _ = ∑ i ∈ R, ∑ t ∈ T, (if marked i t then 1 else 0) := by
      simp
    _ = ∑ t ∈ T, ∑ i ∈ R, (if marked i t then 1 else 0) := sum_comm
    _ = ∑ t ∈ T, (R.filter (fun i => marked i t)).card := by simp
    _ ≤ ∑ _t ∈ T, 1 := sum_le_sum each
    _ = _ := by simp

theorem three_label_bound {α : Type*} (R : Finset α) (counts : α → ℝ)
    {total mass error : ℝ} (ht : total ≤ 1 + error)
    (hm : ∀ i ∈ R, mass^3 - error ≤ counts i)
    (hpack : (∑ i ∈ R, counts i) ≤ total) :
    (R.card : ℝ)*mass^3 ≤ 1 + ((R.card : ℝ)+1)*error := by
  have h := (sum_le_sum hm).trans (hpack.trans ht)
  simp only [sum_const, nsmul_eq_mul] at h
  linarith only [h]

theorem lift_concentration {d p P ε : ℝ}     (hmax : d*P^2*p ≤ 1) (hdensity : 1-ε ≤ d*p^3) :
    (1-ε)*P^2 ≤ p^2 := by
  have hu := mul_le_mul_of_nonneg_right hdensity (sq_nonneg P)
  have hv := mul_le_mul_of_nonneg_right hmax (sq_nonneg p)
  nlinarith only [hu,hv]

end W34SimultaneousPacking
