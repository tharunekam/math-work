import SinkOutmap

/-! Directionally weighted signed degree in a separating cube orientation. -/

open Finset
open scoped BigOperators Classical

namespace MathFleet.W58.WeightedSinkProfile

open MathFleet.W58.SinkOutmap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bitSign (y : Bool) : ℝ := if y then 1 else -1

noncomputable def vertexSign (x : Cube ι) : ℝ :=
  if Even (weight x) then 1 else -1

noncomputable def rowTotal (F : Cube ι → Cube ι) (i : ι) : ℝ :=
  ∑ x : Cube ι, vertexSign x * bitSign (F x i)

noncomputable def score (a : ι → ℝ) (y : Cube ι) : ℝ :=
  ∑ i, a i * bitSign (y i)

theorem weighted_sum (F : Cube ι → Cube ι) (a : ι → ℝ) :
    (∑ i, a i * rowTotal F i) = ∑ x : Cube ι, vertexSign x * score a (F x) := by
  simp only [rowTotal, score, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem abs_vertex_score (F : Cube ι → Cube ι) (a : ι → ℝ) (x : Cube ι) :
    |vertexSign x * score a (F x)| = |score a (F x)| := by
  by_cases h : Even (weight x) <;> simp [vertexSign, h]

theorem sum_abs_vertex_score {F : Cube ι → Cube ι} (hF : Separates F) (a : ι → ℝ) :
    (∑ x : Cube ι, |vertexSign x * score a (F x)|) = ∑ y : Cube ι, |score a y| := by
  simp_rw [abs_vertex_score]
  exact Equiv.sum_comp (outEquiv F hF) (fun y => |score a y|)

theorem weighted_upper {F : Cube ι → Cube ι} (hF : Separates F) (a : ι → ℝ) :
    (∑ i, a i * rowTotal F i) ≤ ∑ y : Cube ι, |score a y| := by
  rw [weighted_sum, ← sum_abs_vertex_score hF]
  exact sum_le_sum (fun x _ => le_abs_self _)

theorem weighted_eq_iff {F : Cube ι → Cube ι} (hF : Separates F) (a : ι → ℝ) :
    (∑ i, a i * rowTotal F i) = (∑ y : Cube ι, |score a y|) ↔
      ∀ x, 0 ≤ vertexSign x * score a (F x) := by
  rw [weighted_sum, ← sum_abs_vertex_score hF]
  constructor
  · intro hs x
    by_contra! hn
    have hlt : (∑ z, vertexSign z * score a (F z)) <
        ∑ z, |vertexSign z * score a (F z)| := by
      apply Finset.sum_lt_sum (fun z _ => le_abs_self _)
      exact ⟨x, mem_univ _, by rw [abs_of_neg hn]; linarith⟩
    exact (ne_of_lt hlt) hs
  · intro h
    exact sum_congr rfl (fun x _ => (abs_of_nonneg (h x)).symm)

#print axioms weighted_upper
#print axioms weighted_eq_iff

end MathFleet.W58.WeightedSinkProfile
