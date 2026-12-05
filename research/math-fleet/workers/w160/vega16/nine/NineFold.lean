import DefectTransfer
import NineVertex

/-! Pull the nine-class weighted result back through a verified homomorphism on the positive Vega support. -/
namespace W160NineFold
open scoped BigOperators
open W160VegaRounding
open W160DefectTransfer

theorem sparse_mask_of_nine_fold (φ : V → W160NineMeaning.V) (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hmap : ∀ x y : V, adj x y → 0 < w x → 0 < w y → W160NineMeaning.rel (φ x) (φ y)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ z ∈ I, w z) ≤ 1/2 ∧
      1/2 - (∑ z ∈ I, w z) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  classical
  have hp (b : W160NineMeaning.V) : 0 ≤ push φ w b := by
    apply Finset.sum_nonneg
    intro x _
    split <;> first | exact hw x | rfl
  have bounds (T : Finset W160NineMeaning.V)
      (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ W160NineMeaning.rel x y) : (∑ x ∈ T, push φ w x) ≤ 2/5 := by
    let I := Finset.univ.filter (fun x => 0 < w x ∧ φ x ∈ T)
    have hindI : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y := by
      intro x hx y hy he
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨c,d⟩ := (Finset.mem_filter.mp hy).2
      exact hT _ b _ d (hmap x y he a c)
    have hv : (∑ b, (if b ∈ T then (1 : ℝ) else 0) * push φ w b) = ∑ b ∈ T, push φ w b := by
      have hT' : Finset.univ.filter (fun b => b ∈ T) = T := by ext b; simp
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hT']
    have hI : (∑ x ∈ I, w x) = ∑ z ∈ T, push φ w z := by
      rw [← hv, ← weighted_push]
      change (∑ x ∈ Finset.univ.filter _, w x) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hpos : 0 < w x
      · by_cases hzin : φ x ∈ T <;> simp [hpos,hzin]
      · have hz := le_antisymm (le_of_not_gt hpos) (hw x)
        simp [hz]
    rw [← hI]
    exact (hind I hindI).le
  obtain ⟨t,ht,hm,he⟩ := W160NineRouting.nine_vertex_sparse_half
    (push φ w) hp ((push_total φ w).trans hn) bounds
  obtain ⟨s,hs,hp'⟩ := lift_capacity φ w t hw ht
  have hs1 : (∑ x, s x) = 1/2 := by rw [← push_total φ s, hp', hm]
  have defect (x y : V) :
      (if adj x y ∧ ¬ W160NineMeaning.rel (φ x) (φ y) then w x*w y else 0) = 0 := by
    split
    next h =>
      by_cases hxp : 0 < w x
      · by_cases hyp : 0 < w y
        · exact (h.2 (hmap x y h.1 hxp hyp)).elim
        · rw [le_antisymm (le_of_not_gt hyp) (hw y),mul_zero]
      · rw [le_antisymm (le_of_not_gt hxp) (hw x),zero_mul]
    next => rfl
  have henergy := energy_with_defect adj W160NineMeaning.rel φ s w hs
  simp only [defect, Finset.sum_const_zero, add_zero, hp'] at henergy
  change energy s ≤ W160Interpolation.edge W160NineMeaning.rel t t at henergy
  apply mask_of_half w s hs hs1
  linarith

end W160NineFold
