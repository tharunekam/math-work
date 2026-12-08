import DefectTransfer
import Andrasfai

/-! Pull the weighted four-regular Andrasfai result back through a verified homomorphism on the positive Vega support. -/
namespace W160CircleFold
open scoped BigOperators
open W160VegaRounding
open W160DefectTransfer

def rel (a b : W160Andrasfai.V) : Prop :=
  4 ≤ (b.val + 11 - a.val) % 11 ∧ (b.val + 11 - a.val) % 11 ≤ 7

instance : DecidableRel rel := fun a b => inferInstanceAs (Decidable (_ ∧ _))

private def windowSet (a : W160Andrasfai.V) : Finset W160Andrasfai.V :=
  (![{0,1,2,3}, {1,2,3,4}, {2,3,4,5}, {3,4,5,6}, {4,5,6,7}, {5,6,7,8}, {6,7,8,9}, {7,8,9,10}, {8,9,10,0}, {9,10,0,1}, {10,0,1,2}] : W160Andrasfai.V → Finset W160Andrasfai.V) a

private theorem win_indep : ∀ a : W160Andrasfai.V, ∀ x ∈ windowSet a,
    ∀ y ∈ windowSet a, ¬ rel x y := by decide +kernel

private theorem win_mass (w : W160Andrasfai.Weight) (a : W160Andrasfai.V) :
    (∑ j ∈ windowSet a, w j) = W160Andrasfai.window w a := by
  fin_cases a <;> norm_num [windowSet, W160Andrasfai.window] <;>
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] <;> ring

private theorem mass_eq (f : W160Andrasfai.Weight) : (∑ i, f i) = W160Andrasfai.mass f := by
  norm_num [Fin.sum_univ_succ, W160Andrasfai.mass] <;> ring <;> rfl

set_option maxHeartbeats 2000000 in
private theorem energy_eq (f : W160Andrasfai.Weight) :
    W160RobustHalf.energy rel f = W160Andrasfai.energy f := by
  simp only [W160RobustHalf.energy, mass_eq, W160Andrasfai.mass, W160Andrasfai.energy]
  norm_num [rel] <;> ring

theorem sparse_mask_of_circle_fold (φ : V → W160Andrasfai.V) (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hmap : ∀ x y : V, adj x y → 0 < w x → 0 < w y → rel (φ x) (φ y)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ z ∈ I, w z) ≤ 1/2 ∧
      1/2 - (∑ z ∈ I, w z) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  classical
  have hp (b : W160Andrasfai.V) : 0 ≤ push φ w b := by
    apply Finset.sum_nonneg
    intro x _
    split <;> first | exact hw x | rfl
  have bounds (T : Finset W160Andrasfai.V)
      (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ rel x y) : (∑ x ∈ T, push φ w x) ≤ 2/5 := by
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
  have hmass : W160Andrasfai.mass (push φ w) = 1 := by rw [← mass_eq, push_total, hn]
  have hwin (i : W160Andrasfai.V) : W160Andrasfai.window (push φ w) i ≤ 2/5 := by
    rw [← win_mass]
    exact bounds (windowSet i) (win_indep i)
  obtain ⟨t,ht,hm,he⟩ := W160Andrasfai.sparse_half (push φ w) hp hmass hwin
  obtain ⟨s,hs,hp'⟩ := lift_capacity φ w t hw ht
  have hs1 : (∑ x, s x) = 1/2 := by rw [← push_total φ s, hp', mass_eq, hm]
  have defect (x y : V) :
      (if adj x y ∧ ¬ rel (φ x) (φ y) then w x*w y else 0) = 0 := by
    split
    next h =>
      by_cases hxp : 0 < w x
      · by_cases hyp : 0 < w y
        · exact (h.2 (hmap x y h.1 hxp hyp)).elim
        · rw [le_antisymm (le_of_not_gt hyp) (hw y),mul_zero]
      · rw [le_antisymm (le_of_not_gt hxp) (hw x),zero_mul]
    next => rfl
  have henergy := energy_with_defect adj rel φ s w hs
  simp only [defect, Finset.sum_const_zero, add_zero, hp'] at henergy
  rw [energy_eq] at henergy
  change energy s ≤ W160Andrasfai.energy t at henergy
  apply mask_of_half w s hs hs1
  linarith

end W160CircleFold
