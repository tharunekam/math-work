import UpperPairClasses
import HistogramObstructions

namespace Erdos132.SixColourFacets

abbrev measured {α β : Type} [DecidableEq β] (vs : List α) (colour : α × α → β) (d : β) : Nat :=
  (colouredClass vs colour d).length

def deleteSite {α : Type} [DecidableEq α] (v : α) (vs : List α) : List α :=
  vs.filter (fun x => decide (x ≠ v))

private theorem class_map_deletion {α β : Type} [DecidableEq α] [DecidableEq β]
    (vs : List α) (colour : α × α → β) (ks : List β) (v : α) :
    (ks.map (colouredClass vs colour)).map (survivingEdges v) =
      ks.map (measured (deleteSite v vs) colour) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact colour_after_deletion vs colour c v

/-- A complete thirteen-vertex distance coloring with the classified
twelve-vertex spectra cannot have just one rare distance. The hypotheses
directly measure colors on the sites and on their one-point deletions. -/
theorem exclude_thirteen_colouring {α β : Type} [DecidableEq α] [DecidableEq β]
    (vs : List α) (vertices : vs.Nodup) (size : vs.length=13) (colour : α × α → β)
    (d : β) (others : List β) (distinct : (d::others).Nodup)
    (positive : 0 < measured vs colour d) (small : measured vs colour d ≤ 13)
    (heavy : ∀ k ∈ others, 14 ≤ measured vs colour k)
    (classified : ∀ v ∈ vs, ∃ row ∈ spectra12,
      row.Perm (measured (deleteSite v vs) colour d ::
        (List.replicate (5-others.length) 0 ++ others.map (measured (deleteSite v vs) colour)))) :
    False := by
  let cls := colouredClass vs colour
  let rare := cls d
  let other := others.map cls
  refine exclude_thirteen_histogram vs vertices size rare ?_ positive small other ?_ ?_ ?_
  · intro e he
    exact upperPairs_valid vertices (List.mem_filter.mp he).1
  · intro es he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact heavy k hk
  · exact colour_budget_13 vs size colour (d::others) distinct
  · intro v hv
    obtain ⟨row,listed,hist⟩ := classified v hv
    refine ⟨row,listed,?_⟩
    change row.Perm (survivingEdges v (colouredClass vs colour d) ::
      (List.replicate (5-(others.map (colouredClass vs colour)).length) 0 ++
       (others.map (colouredClass vs colour)).map (survivingEdges v)))
    rw [List.length_map,class_map_deletion,colour_after_deletion]
    exact hist

/-- The six-color, fourteen-site boundary reduced to the unordered
frequencies on each measured thirteen-site deletion. -/
theorem exclude_fourteen_colouring {α β : Type} [DecidableEq α] [DecidableEq β]
    (vs : List α) (vertices : vs.Nodup) (size : vs.length=14) (colour : α × α → β)
    (d h : β) (others : List β) (distinct : (d::h::others).Nodup)
    (positive : 0 < measured vs colour d) (small : measured vs colour d ≤ 14)
    (common : 15 ≤ measured vs colour h)
    (heavy : ∀ k ∈ others, 15 ≤ measured vs colour k ∧ measured vs colour k ≤ measured vs colour h)
    (classified : ∀ v ∈ vs, ∃ row ∈ spectra13,
      row.Perm (measured (deleteSite v vs) colour d :: measured (deleteSite v vs) colour h ::
        others.map (measured (deleteSite v vs) colour))) : False := by
  let cls := colouredClass vs colour
  let rare := cls d
  let high := cls h
  let other := others.map cls
  refine exclude_fourteen_histogram vs vertices size rare high ?_ ?_ positive small common other ?_ ?_ ?_
  · intro e he
    exact upperPairs_valid vertices (List.mem_filter.mp he).1
  · intro e he
    exact upperPairs_valid vertices (List.mem_filter.mp he).1
  · intro es he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact heavy k hk
  · have budget := colour_budget_14 vs size colour (d::h::others) distinct
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc,rare,high,cls,other] using budget
  · intro v hv
    obtain ⟨row,listed,hist⟩ := classified v hv
    refine ⟨row,listed,?_⟩
    change row.Perm (survivingEdges v (colouredClass vs colour d) ::
      survivingEdges v (colouredClass vs colour h) ::
      (others.map (colouredClass vs colour)).map (survivingEdges v))
    rw [class_map_deletion,colour_after_deletion,colour_after_deletion]
    exact hist

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.exclude_thirteen_colouring
#print axioms Erdos132.SixColourFacets.exclude_fourteen_colouring
