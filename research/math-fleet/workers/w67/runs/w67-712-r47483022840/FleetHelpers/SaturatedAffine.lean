import FleetHelpers.TemplateCompression
import FleetHelpers.MaximalColourWords

/-! In a maximal K4-free template, the compatible-pair chord inequality
is always an equality, with arbitrary many outside colours and weights. -/
noncomputable section
namespace FleetHelpers.SaturatedTemplate
open scoped BigOperators
open FleetHelpers.TemplateCompression
open Classical in
def weightOf {I : Type*} (s : Finset I) (p : I → Prop) (z : I → ℝ) : ℝ :=
  ∑ k ∈ s, if p k then z k else 0

theorem equal_column_weights {I : Type*} {A : I → I → I → Prop} (sym : Symmetry A)
    (free : Free A) (sat : Maximal A) {i j : I} (hne : i ≠ j)
    (hc : Compatible (rawRule sym free) i j) (s : Finset I)
    (out : ∀ k ∈ s, k ≠ i ∧ k ≠ j) (z : I → ℝ) :
    weightOf s (A i i) z = weightOf s (A i j) z ∧
    weightOf s (A j j) z = weightOf s (A i j) z := by
  classical
  have same (k : I) (hk : k ∈ s) : (A i j k ↔ A i i k) ∧ (A i j k ↔ A j j k) :=
    column_equivalences (saturated_of_maximal sym free sat) hne hc k (out k hk).1 (out k hk).2
  constructor <;> apply Finset.sum_congr rfl <;> intro k hk
  · rw [(same k hk).1]
  · rw [(same k hk).2]

theorem maximal_affine {I : Type*} {A : I → I → I → Prop} (sym : Symmetry A)
    (free : Free A) (sat : Maximal A) {i j : I} (hne : i ≠ j)
    (hc : Compatible (rawRule sym free) i j) (s : Finset I)
    (out : ∀ k ∈ s, k ≠ i ∧ k ≠ j) (z : I → ℝ) (c l m x y : ℝ) :
    let f := faceValue c l m (weightOf s (A i i) z) (weightOf s (A i j) z)
      (weightOf s (A j j) z) 0 0
    x*f (x+y) 0+y*f 0 (x+y) = (x+y)*f x y := by
  dsimp only
  apply sub_eq_zero.mp
  rw [chord]
  obtain ⟨hi,hj⟩ := equal_column_weights sym free sat hne hc s out z
  rw [hi,hj]
  ring

end FleetHelpers.SaturatedTemplate
