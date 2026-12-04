/- SPDX-License-Identifier: Apache-2.0
Recover the actual numerical labels of the two separated regions from
the allocated role cursor. Their common maximal child is unique.
-/
import W19MixedFirstSplit
namespace W19MixedSplitLabels
open W19PredictedHeader W19CausalCursor W19MixedFirstSplit

private theorem tagged (xs : List (HeaderReader×ℕ)) (r : HeaderReader) (m : ℕ)
    (h : xs.map Prod.fst=List.replicate m r) :
    xs=(xs.map Prod.snd).map (Prod.mk r) ∧ (xs.map Prod.snd).length=m := by
  have len : xs.length=m := by simpa using congrArg List.length h
  have all := List.map_eq_replicate_iff.mp (len.symm ▸ h)
  refine ⟨?_,by simpa using len⟩
  rw [List.map_map]
  conv_lhs => rw [← List.map_id xs]
  apply List.map_congr_left
  rintro ⟨s,n⟩ hn
  have eq : s=r := all _ hn
  subst s
  rfl

theorem labels {A V n} (c : NodeCursor A V (bands n)) :
    ∃ (low high : List ℕ) (z : ℕ),low.length=n+1 ∧ high.length=n+1 ∧
      headerIndices true c.marks=low++[z] ∧ headerIndices false c.marks=high++[z] ∧
      (low++high++[z]).Pairwise (·<·) ∧
      ∀ x,x∈headerIndices true c.marks ∧ x∈headerIndices false c.marks ↔ x=z := by
  obtain ⟨ls,us,marks,lsRoles,usRole⟩ := List.map_eq_append_iff.mp c.roles
  obtain ⟨lo,hi,lsEq,loRole,hiRole⟩ := List.map_eq_append_iff.mp lsRoles
  obtain ⟨⟨rd,z⟩,terminal,rdEq⟩ := List.map_eq_singleton_iff.mp usRole
  change rd=HeaderReader.both at rdEq
  subst rd
  obtain ⟨loEq,ll⟩ := tagged lo .second (n+1) loRole
  obtain ⟨hiEq,hl⟩ := tagged hi .first (n+1) hiRole
  let low := lo.map Prod.snd
  let high := hi.map Prod.snd
  have eq : c.marks=(low.map (Prod.mk .second)++high.map (Prod.mk .first))++[(.both,z)] := by
    rw [marks,terminal,lsEq]
    exact congrArg₂ (·++·) (congrArg₂ (·++·) loEq hiEq) rfl
  have projT : headerIndices true c.marks=low++[z] := by
    simp [eq,headerIndices,List.filter_map,Function.comp_def,HeaderReader.reads]
  have projF : headerIndices false c.marks=high++[z] := by
    simp [eq,headerIndices,List.filter_map,Function.comp_def,HeaderReader.reads]
  have sort := (List.pairwise_append.mp c.ordered).1
  rw [eq] at sort
  have sorted : (low++high++[z]).Pairwise (·<·) := by simpa [Function.comp_def] using sort
  refine ⟨low,high,z,ll,hl,projT,projF,sorted,?_⟩
  intro x
  rw [projT,projF]
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨xl|e,xh|e⟩
    · exact (Nat.lt_irrefl x ((List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 x xl x xh)).elim
    all_goals exact e
  · intro h
    exact ⟨Or.inr h,Or.inr h⟩

end W19MixedSplitLabels
