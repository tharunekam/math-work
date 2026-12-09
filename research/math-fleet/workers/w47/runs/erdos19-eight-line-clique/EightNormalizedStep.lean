import EightFiniteForms
import SevenSelection

namespace Erdos19.EightSearch

/-- Selecting one old type moves exactly one occurrence with that type to
the next half of the incidence mask range. -/
theorem markFirst_perm (bit m : Nat) (xs : List Nat) (member : m∈xs) :
    (markFirst bit m xs).Perm ((m+bit)::xs.erase m) := by
  induction xs with
  | nil => simp at member
  | cons a xs ih =>
    by_cases same : a=m
    · subst a
      simp [markFirst]
    · have tail : m∈xs := (List.mem_cons.mp member).resolve_left same.symm
      have exchange := ((ih tail).cons a).trans (List.Perm.swap (m+bit) a (xs.erase m))
      simpa [markFirst,same,same.symm,List.erase_cons] using exchange

/-- The output multiset is independent of which occurrences are moved first. -/
theorem move_firsts (bit : Nat) (selected before rest : List Nat)
    (partition : before.Perm (selected++rest)) :
    (selected.foldl (fun xs m => markFirst bit m xs) before).Perm
      (selected.map (·+bit) ++ rest) := by
  induction selected generalizing before rest with
  | nil => simpa using partition
  | cons m ms ih =>
    have present : m∈before := partition.mem_iff.mpr (by simp)
    have cut : (before.erase m).Perm (ms++rest) := by simpa using partition.erase m
    have updated := (markFirst_perm bit m before present).trans
      ((cut.cons (m+bit)).trans List.perm_middle.symm)
    exact (ih _ _ updated).trans List.perm_middle

/-- Any physical row addition with distinct, pairwise-disjoint occupied
types is visited by the executable first-occurrence search. New zero-type
points enter with their full multiplicity, including on the seventh line. -/
theorem normalized_addition (bit spent fresh : Nat) (last : Bool)
    (before marked unmarked : List Nat)
    (partition : before.Perm (marked++unmarked)) (distinct : marked.Nodup)
    (separate : ∀ x∈marked,∀ y∈marked,x≠y → x &&& y=0)
    (small : 3≤marked.length+fresh) (large : marked.length+fresh≤5)
    (space : before.length+fresh≤13)
    (budget : spent+E19Seven.cost (marked.length+fresh)+(if last then 0 else 2)≤23)
    (full : last=false ∨ before.length+fresh=13) :
    ∃ after, (after,spent+E19Seven.cost (marked.length+fresh))∈appendLine bit last before spent ∧
      after.Perm ((marked.map (·+bit) ++ unmarked) ++ List.replicate fresh bit) := by
  let selection := E19Seven.normalizeSelection (oldTypes before) marked
  have choose : selection.Perm marked := by
    apply E19Seven.normalized_selection _ _ (nodup_oldTypes _) distinct
    intro x hx
    exact mem_oldTypes.mpr (partition.mem_iff.mpr (List.mem_append_left _ hx))
  have dis : selection.Pairwise (fun x y => x &&& y=0) := by
    have nodup : selection.Nodup := (nodup_oldTypes before).filter _
    apply nodup.imp_of_mem
    intro x y hx hy ne
    exact separate x (choose.mem_iff.mp hx) y (choose.mem_iff.mp hy) ne
  have chosen := E19Seven.site_choices_complete 0 (show selection.Sublist (oldTypes before)
    from List.filter_sublist) (by simp) dis
  let moved := selection.foldl (fun xs m => markFirst bit m xs) before
  refine ⟨moved++List.replicate fresh bit,?_,?_⟩
  · unfold appendLine
    apply List.mem_flatMap.mpr
    refine ⟨selection.length,List.mem_range.mpr (by have e:=choose.length_eq; omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨selection,chosen,List.mem_filterMap.mpr ⟨fresh,?_,?_⟩⟩
    · apply List.mem_range.mpr
      have e:=choose.length_eq
      omega
    · simp [choose.length_eq,small,space,budget,full,moved]
  · have a := move_firsts bit selection before unmarked
        (partition.trans (choose.symm.append_right _))
    exact (a.trans ((choose.map (·+bit)).append_right _)).append_right _

#print axioms normalized_addition
end Erdos19.EightSearch
