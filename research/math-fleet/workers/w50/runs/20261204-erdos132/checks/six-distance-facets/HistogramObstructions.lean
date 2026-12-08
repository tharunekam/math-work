import UnlabelledDeletionHistograms

namespace Erdos132.SixColourFacets

private theorem sum_lengths_lower {α : Type} (xs : List (List α)) (b : Nat)
    (lower : ∀ x ∈ xs, b ≤ x.length) :
    xs.length*b ≤ (xs.map List.length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := lower x (by simp)
    have h := ih (fun a ha => lower a (by simp [ha]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega

private theorem twelve_at_most_one_missing : spectra12.all (fun row => decide (row.count 0 ≤ 1)) = true :=
  by decide
private theorem thirteen_six_labels : spectra13.all (fun row => decide (row.length=6)) = true :=
  by decide

/-- Thirteen-point exclusion from only original length-class sizes and
the unordered twelve-point deletion histograms. -/
theorem exclude_thirteen_histogram {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=13) (rare : List (α × α))
    (valid : ∀ p ∈ rare, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (positive : 0 < rare.length) (small : rare.length ≤ 13) (other : List (List (α × α)))
    (heavy : ∀ es ∈ other, 14 ≤ es.length) (mass : rare.length + (other.map List.length).sum ≤ 78)
    (hist : ∀ v ∈ vs, ∃ row ∈ spectra12,
      row.Perm (survivingEdges v rare :: (List.replicate (5-other.length) 0 ++ other.map (survivingEdges v)))) :
    False := by
  have minmass := sum_lengths_lower other 14 heavy
  let q : Fin 7 := ⟨other.length+1,by omega⟩
  let r : Fin 14 := ⟨rare.length, by omega⟩
  have pad : 6-q.val = 5-other.length := by change 6-(other.length+1)=_; omega
  have ne : vs ≠ [] := fun h => by simp [h] at size
  obtain ⟨row,rr,perm⟩ := hist (vs.head ne) (List.head_mem ne)
  have missing := of_decide_eq_true (List.all_eq_true.mp twelve_at_most_one_missing row rr)
  have count := perm.count_eq 0
  have lower : (List.replicate (5-other.length) 0 ++ other.map (survivingEdges (vs.head ne))).count 0 ≤
      (survivingEdges (vs.head ne) rare :: (List.replicate (5-other.length) 0 ++ other.map (survivingEdges (vs.head ne)))).count 0 :=
    List.count_le_count_cons
  simp only [List.count_append,List.count_replicate_self] at lower
  have five : 5 ≤ q.val := by change 5 ≤ other.length+1; omega
  apply no_thirteen_classified_edges vs unique size rare valid q r five positive rfl other heavy mass
  intro v hv
  obtain ⟨row,listed,hrow⟩ := hist v hv
  rw [← pad] at hrow
  exact ⟨row,listed,align_twelve_histogram _ q.val _ five row listed other hrow⟩

/-- Fourteen-point exclusion with six global labels, without bounded-index,
projected-candidate, or ordering assumptions on the supplied histograms. -/
theorem exclude_fourteen_histogram {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=14) (rare high : List (α × α))
    (vr : ∀ p ∈ rare, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (vh : ∀ p ∈ high, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (positive : 0 < rare.length) (small : rare.length ≤ 14) (common : 15 ≤ high.length)
    (other : List (List (α × α))) (heavy : ∀ es ∈ other, 15 ≤ es.length ∧ es.length ≤ high.length)
    (mass : rare.length + high.length + (other.map List.length).sum ≤ 91)
    (hist : ∀ v ∈ vs, ∃ row ∈ spectra13,
      row.Perm (survivingEdges v rare :: survivingEdges v high :: other.map (survivingEdges v))) :
    False := by
  have ne : vs ≠ [] := fun h => by simp [h] at size
  obtain ⟨row,listed,hrow⟩ := hist (vs.head ne) (List.head_mem ne)
  have n := of_decide_eq_true (List.all_eq_true.mp thirteen_six_labels row listed)
  have eq := hrow.length_eq
  simp only [List.length_cons,List.length_map] at eq
  have four : other.length=4 := by omega
  have minmass := sum_lengths_lower other 15 (fun es h => (heavy es h).1)
  rw [four] at minmass
  let r : Fin 15 := ⟨rare.length,by omega⟩
  let m : Fin 32 := ⟨high.length,by omega⟩
  have bound : rare.length + high.length + 60 ≤ 91 := by omega
  apply no_fourteen_classified_edges vs unique size rare high vr vh r m positive common bound rfl rfl
    other heavy mass
  intro v hv
  obtain ⟨row,listed,perm⟩ := hist v hv
  exact ⟨row,listed,align_thirteen_histogram _ _ _ row other perm⟩

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.exclude_thirteen_histogram
#print axioms Erdos132.SixColourFacets.exclude_fourteen_histogram
