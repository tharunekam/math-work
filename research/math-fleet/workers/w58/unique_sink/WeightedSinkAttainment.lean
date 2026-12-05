import CubeBranchSinkBridge
import SinkPerturb

/-! A separating cube orientation attains the absolute weighted sign moment
for every finite nonempty cube and every real vector of axis weights. -/

open Finset
open scoped BigOperators Classical
noncomputable section

namespace MathFleet.W58.WeightedSinkAttainment

open MathFleet.W58.WeightedSinkProfile MathFleet.W58.CubeBranchSinkBridge

theorem score_neg_weights {n : ℕ} (a : Fin n → ℝ) (y : SinkOutmap.Cube (Fin n)) :
    score (fun i => -a i) y = -score a y := by
  unfold score
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem generic_weighted_max {n : ℕ} (a : Fin n → ℝ) (ha : ∀ y, score a y ≠ 0) :
    ∃ F : SinkOutmap.Cube (Fin n) → SinkOutmap.Cube (Fin n), SinkOutmap.Separates F ∧
      (∑ i, a i * rowTotal F i) = ∑ y : SinkOutmap.Cube (Fin n), |score a y| := by
  let b : Fin n → ℝ := fun i => -a i
  have hb (y : SinkOutmap.Cube (Fin n)) : score b y = -score a y :=
    score_neg_weights a y
  have hg : CubeBranchOutmap.Generic b :=
    generic_of_scores_ne_zero b (fun y => by rw [hb]; exact neg_ne_zero.mpr (ha y))
  let G := CubeBranchOutmap.branchMap b
  have hG : SinkOutmap.Separates G :=
    (separates_iff_sink G).mp (CubeBranchOutmap.branchMap_separates b hg)
  let e := SinkOutmap.outEquiv G hG
  have hO : SinkOutmap.Separates e.symm := SinkOutmap.separates_symm e hG
  refine ⟨e.symm, hO, (weighted_eq_iff hO a).mpr ?_⟩
  intro x
  have hp := CubeBranchOutmap.branchMap_parity b hg (e.symm x)
  change CubeBranchOutmap.cubeParity (e (e.symm x)) =
    (if CubeBranchOutmap.signedScore b (e.symm x) < 0 then true else false) at hp
  rw [e.apply_symm_apply, signedScore_eq_neg_score, hb, neg_neg] at hp
  by_cases hneg : score a (e.symm x) < 0
  · have htrue : CubeBranchOutmap.cubeParity x = true := by
      simpa only [if_pos hneg] using hp
    have hnot : ¬ Even (SinkOutmap.weight x) := by
      intro he
      have hf := (parity_false_iff_even x).mpr he
      rw [htrue] at hf
      exact Bool.noConfusion hf
    rw [vertexSign, if_neg hnot, neg_one_mul]
    linarith
  · have he : Even (SinkOutmap.weight x) := (parity_false_iff_even x).mp (by
      simpa only [if_neg hneg] using hp)
    rw [vertexSign, if_pos he, one_mul]
    exact le_of_not_gt hneg

theorem exists_weighted_max {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∃ F : SinkOutmap.Cube (Fin n) → SinkOutmap.Cube (Fin n), SinkOutmap.Separates F ∧
      (∑ i, a i * rowTotal F i) = ∑ y : SinkOutmap.Cube (Fin n), |score a y| :=
  SinkPerturb.exact_of_generic ⟨0, hn⟩ (fun b hb => generic_weighted_max b hb) a

#print axioms generic_weighted_max
#print axioms exists_weighted_max

end MathFleet.W58.WeightedSinkAttainment
