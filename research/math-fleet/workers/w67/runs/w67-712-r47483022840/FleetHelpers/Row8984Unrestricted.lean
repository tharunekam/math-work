import FleetHelpers.Row8984Result
import FleetHelpers.Row8984BoundaryResult
import FleetHelpers.TemplateAtomBound

noncomputable section
namespace FleetHelpers.Row8984
open scoped BigOperators

private def accepted (i j k : I) : Prop := tensor i j k = 1

private theorem swap12 : ∀ i j k, accepted i j k ↔ accepted j i k := by
  unfold accepted
  decide +kernel

private theorem swap23 : ∀ i j k, accepted i j k ↔ accepted i k j := by
  unfold accepted
  decide +kernel

private theorem free : TemplateAtomBound.free accepted := by
  unfold TemplateAtomBound.free accepted
  decide +kernel

private theorem entry_eq (i j k : I) :
    TemplateAtomBound.entry accepted i j k = (tensor i j k : ℝ) := by
  by_cases h : (payload i j).testBit k.val <;>
    simp [TemplateAtomBound.entry, TournamentPattern.flag, accepted, tensor, h]

private theorem score_eq (x : I → ℝ) :
    TournamentPattern.score (TemplateAtomBound.entry accepted) x = CubicForms.score tensor x := by
  unfold TournamentPattern.score CubicForms.score
  simp only [entry_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem slice_eq (x : I → ℝ) (t : I) :
    TournamentPattern.slice (TemplateAtomBound.entry accepted) x t = StationaryForms.slice tensor x t := by
  unfold TournamentPattern.slice StationaryForms.slice
  simp only [entry_eq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted_upper (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1) :
    CubicForms.score tensor x ≤ 5/9 := by
  classical
  have xin : x ∈ stdSimplex ℝ I := ⟨nn,mass⟩
  have cont : Continuous (CubicForms.score tensor) := by unfold CubicForms.score; fun_prop
  obtain ⟨y,hy,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn ⟨x,xin⟩ cont.continuousOn
  apply (hmax xin).trans
  by_contra! above
  have largest (z : I → ℝ) (hn : ∀ i, 0 ≤ z i) (hm : ∑ i, z i = 1) :
      TournamentPattern.score (TemplateAtomBound.entry accepted) z ≤
      TournamentPattern.score (TemplateAtomBound.entry accepted) y := by
    rw [score_eq,score_eq]
    exact hmax ⟨hn,hm⟩
  have cap (i : I) : y i ≤ 1/3 :=
    (TemplateAtomBound.diffuse_of_counterexample accepted swap12 swap23 free y hy.1 hy.2
      largest (by rwa [score_eq]) i).le
  apply (not_lt_of_ge ?_) above
  by_cases zero : ∃ i, y i = 0
  · exact boundary_upper y hy.1 cap hy.2 zero
  apply stationary_upper y hy.1 cap hy.2
  intro i
  have pos : 0 < y i := lt_of_le_of_ne (hy.1 i) (fun e => zero ⟨i,e.symm⟩)
  have h := SimplexStationarity.conditional_eq (TemplateAtomBound.entry accepted)
    (fun a b c => congrArg TournamentPattern.flag (propext (swap12 a b c)))
    (fun a b c => congrArg TournamentPattern.flag (propext (swap23 a b c)))
    y hy.1 hy.2 largest i pos
  change TournamentPattern.slice (TemplateAtomBound.entry accepted) y i =
    TournamentPattern.score (TemplateAtomBound.entry accepted) y at h
  simpa only [slice_eq,score_eq] using h

private def anchor : I → ℝ := ![1/3,1/3,1/3,0,0,0]

/-- Integer multiplicities for the explicit attaining support. -/
private def anchorEntry (i : I) : ℤ := if i.val < 3 then 1 else 0

private theorem anchor_entry (i : I) : anchor i = (anchorEntry i : ℝ) / 3 := by
  fin_cases i <;> norm_num [anchor, anchorEntry]

private theorem anchor_count :
    (∑ i, ∑ j, ∑ k, tensor i j k * anchorEntry i * anchorEntry j * anchorEntry k) = 15 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem attained : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
    CubicForms.score tensor x = 5/9 := by
  refine ⟨anchor, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [anchor]
  · norm_num [anchor,Fin.sum_univ_succ]
  · have real_count :
        (∑ i, ∑ j, ∑ k, (tensor i j k : ℝ) * (anchorEntry i : ℝ) *
          (anchorEntry j : ℝ) * (anchorEntry k : ℝ)) = 15 := by
      exact_mod_cast anchor_count
    calc
      CubicForms.score tensor anchor =
          (∑ i, ∑ j, ∑ k, (tensor i j k : ℝ) * (anchorEntry i : ℝ) *
            (anchorEntry j : ℝ) * (anchorEntry k : ℝ)) / 27 := by
        simp only [CubicForms.score, anchor_entry, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 5/9 := by rw [real_count]; norm_num

#print axioms weighted_upper
#print axioms attained
end FleetHelpers.Row8984
