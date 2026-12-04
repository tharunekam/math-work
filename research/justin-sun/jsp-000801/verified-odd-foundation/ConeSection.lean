module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! Algebraic soundness of the homogeneous section step used in the exact cone certificates. -/
@[expose] public section
namespace JSP801.Cone
open Finset

/-- A nonconstant linear form vanishing at a strictly positive ray combination
takes both signs on the participating rays. -/
theorem both_signs_of_zero {ι : Type*} (I : Finset ι) (w h : ι → ℚ)
    (pos : ∀ i ∈ I, 0 < w i) (nontrivial : ∃ i ∈ I, h i ≠ 0)
    (vanish : ∑ i ∈ I, w i * h i = 0) :
    (∃ i ∈ I, h i < 0) ∧ (∃ i ∈ I, 0 < h i) := by
  obtain ⟨j,hj,ne⟩ := nontrivial
  constructor
  · by_contra! no
    have hit := lt_of_le_of_ne (no j hj) (Ne.symm ne)
    have s := Finset.sum_pos'
      (fun i hi ↦ mul_nonneg (pos i hi).le (no i hi))
      ⟨j,hj,mul_pos (pos j hj) hit⟩
    exact (ne_of_gt s) vanish
  · by_contra! no
    have hit := lt_of_le_of_ne (no j hj) ne
    have s := Finset.sum_pos'
      (fun i hi ↦ mul_nonneg (pos i hi).le (neg_nonneg.mpr (no i hi)))
      ⟨j,hj,mul_pos (pos j hj) (neg_pos.mpr hit)⟩
    simp only [mul_neg,Finset.sum_neg_distrib,vanish,neg_zero,lt_self_iff_false] at s

/-- Exact decomposition of a hyperplane section into pairs of rays having
opposite signs. Zero-evaluation rays carry their original coefficients.
The formula is simultaneous in every ambient coordinate. -/
theorem clip_decomposition {ι κ γ : Type*} (P : Finset ι) (Q : Finset κ)
    (wp hp : ι → ℚ) (wq hq : κ → ℚ) (p : ι → γ → ℚ) (q : κ → γ → ℚ)
    (posp : ∀ i ∈ P, 0 < wp i) (posq : ∀ j ∈ Q, 0 < wq j)
    (plus : ∀ i ∈ P, 0 < hp i) (nonempty : P.Nonempty)
    (balanced : ∑ i ∈ P, wp i * hp i = ∑ j ∈ Q, wq j * (-hq j)) :
    ∃ weight : ι → κ → ℚ, (∀ i ∈ P, ∀ j ∈ Q, 0 < weight i j) ∧
      ∀ k, ∑ i ∈ P, ∑ j ∈ Q, weight i j * (hp i * q j k - hq j * p i k) =
        (∑ i ∈ P, wp i * p i k) + (∑ j ∈ Q, wq j * q j k) := by
  let S := ∑ i ∈ P, wp i * hp i
  obtain ⟨a,ha⟩ := nonempty
  have sPos : 0 < S := Finset.sum_pos'
    (fun i hi ↦ (mul_pos (posp i hi) (plus i hi)).le) ⟨a,ha,mul_pos (posp a ha) (plus a ha)⟩
  refine ⟨fun i j ↦ wp i * wq j / S,
    fun i hi j hj ↦ div_pos (mul_pos (posp i hi) (posq j hj)) sPos, ?_⟩
  intro k
  apply (mul_right_cancel₀ (ne_of_gt sPos))
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ P, ∑ j ∈ Q,
        ((wp i * hp i) * (wq j * q j k) + (wp i * p i k) * (wq j * (-hq j))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      change (wp i * wq j / S * (hp i * q j k - hq j * p i k)) * S = _
      rw [mul_right_comm,div_mul_cancel₀ _ (ne_of_gt sPos)]
      ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [← Finset.sum_mul_sum,← Finset.sum_mul_sum,← balanced]
      change S * (∑ j ∈ Q, wq j * q j k) + (∑ i ∈ P, wp i * p i k) * S = _
      ring

#print axioms both_signs_of_zero
#print axioms clip_decomposition
end JSP801.Cone
