import ThreePattern
import QuadraticMasks
import ScaledIrrational

namespace Erdos132.Seven
open Erdos132.PlanarGram Erdos132.FiveColors

/-- Canonical order for all ten ratio-three masks: the unique long edge
is 23, or the long triangle is 123. -/
def threeRenumber : Bool → Bool → Bool → Bool → Bool → Bool → (Fin 4 → Fin 4)
  | true, false, false, false, false, false => ![2,3,0,1]
  | false, true, false, false, false, false => ![1,3,0,2]
  | false, false, true, false, false, false => ![1,2,0,3]
  | false, false, false, true, false, false => ![0,3,1,2]
  | false, false, false, false, true, false => ![0,2,1,3]
  | false, false, false, false, false, true => ![0,1,2,3]
  | true, true, false, true, false, false => ![3,0,1,2]
  | true, false, true, false, true, false => ![2,0,1,3]
  | false, true, true, false, false, true => ![1,0,2,3]
  | false, false, false, true, true, true => ![0,1,2,3]
  | _, _, _, _, _, _ => ![0,1,2,3]

instance (a b c d e f : Bool) : Decidable (threePatterns a b c d e f) := by
  unfold threePatterns
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem three_renumber_masks : ∀ a b c d e f : Bool,
    threePatterns a b c d e f →
    (Renumbers (threeRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false false false true) ∨
     Renumbers (threeRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false false true true true)) := by
  decide

/-- Reordering arbitrary scaled anchors gives either a unit rhombus or
a centered equilateral triangle, expressed by their six squared lengths. -/
theorem reindex_ratio_three (q : Fin 4 → Plane) {a : ℝ} (ha : 0<a)
    (anchor : ∀ i j, i≠j → sqDist (q i) (q j)=a ∨ sqDist (q i) (q j)=3*a) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧
      sqDist (q (σ 0)) (q (σ 1))=a ∧
      sqDist (q (σ 0)) (q (σ 2))=a ∧
      sqDist (q (σ 0)) (q (σ 3))=a ∧
      sqDist (q (σ 2)) (q (σ 3))=3*a ∧
      ((sqDist (q (σ 1)) (q (σ 2))=a ∧ sqDist (q (σ 1)) (q (σ 3))=a) ∨
       (sqDist (q (σ 1)) (q (σ 2))=3*a ∧ sqDist (q (σ 1)) (q (σ 3))=3*a)) := by
  classical
  let Q := normalizePlane a ∘ q
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j)≠a)
  have labels (i j : Fin 4) (ne : i≠j) :
      sqDist (q i) (q j)=a*weight (lab i j) 3 := by
    rcases anchor i j ne with h|h
    · simp [lab,h,weight]
    · have hn : sqDist (q i) (q j)≠a := by rw [h]; linarith
      simpa [lab,hn,weight,mul_comm] using h
  have normalized (i j : Fin 4) (ne : i≠j) :
      sqDist (Q i) (Q j)=weight (lab i j) 3 := by
    change sqDist (normalizePlane a (q i)) (normalizePlane a (q j))=_
    rw [sqDist_normalize a ha.le,labels i j ne,mul_comm a _,mul_div_cancel_right₀ _ ha.ne']
  let raw := fourAdj (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  let σ := threeRenumber (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3)
  have rawlabels : ∀ i j, i≠j → sqDist (Q i) (Q j)=weight (raw i j) 3 :=
    fourAdj_distance_labels Q 3 lab normalized
  have masks := three_renumber_masks _ _ _ _ _ _ (three_anchor_patterns q lab ha labels)
  change Renumbers σ raw (fourAdj false false false false false true) ∨
    Renumbers σ raw (fourAdj false false false true true true) at masks
  have back {i j : Fin 4} {t : ℝ} (h : sqDist (Q i) (Q j)=t) :
      sqDist (q i) (q j)=t*a := by
    change sqDist (normalizePlane a (q i)) (normalizePlane a (q j))=t at h
    rw [sqDist_normalize a ha.le] at h
    exact (div_eq_iff ha.ne').mp h
  rcases masks with m|m
  · have h := renumber_distance_labels Q 3 raw _ σ rawlabels m
    refine ⟨σ,m.1,?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 1))=1 from h 0 1 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 2))=1 from h 0 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 3))=1 from h 0 3 (by decide))
    · exact back (show sqDist (Q (σ 2)) (Q (σ 3))=3 from h 2 3 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 1)) (Q (σ 2))=1 from h 1 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 1)) (Q (σ 3))=1 from h 1 3 (by decide))
  · have h := renumber_distance_labels Q 3 raw _ σ rawlabels m
    refine ⟨σ,m.1,?_,?_,?_,?_,Or.inr ⟨?_,?_⟩⟩
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 1))=1 from h 0 1 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 2))=1 from h 0 2 (by decide))
    · simpa only [one_mul] using back (show sqDist (Q (σ 0)) (Q (σ 3))=1 from h 0 3 (by decide))
    · exact back (show sqDist (Q (σ 2)) (Q (σ 3))=3 from h 2 3 (by decide))
    · exact back (show sqDist (Q (σ 1)) (Q (σ 2))=3 from h 1 2 (by decide))
    · exact back (show sqDist (Q (σ 1)) (Q (σ 3))=3 from h 1 3 (by decide))

end Erdos132.Seven
#print axioms Erdos132.Seven.three_renumber_masks
#print axioms Erdos132.Seven.reindex_ratio_three
