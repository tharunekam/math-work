import SevenPromotion

namespace E19Seven

def normalizeSelection (allowed marked : List Nat) :=
  allowed.filter (fun p => decide (p∈marked))

theorem normalized_selection (allowed marked : List Nat)
    (allowedDistinct : allowed.Nodup) (markedDistinct : marked.Nodup)
    (subset : ∀ p∈marked,p∈allowed) :
    (normalizeSelection allowed marked).Perm marked := by
  apply (List.perm_ext_iff_of_nodup (allowedDistinct.filter _) markedDistinct).mpr
  intro a
  exact ⟨fun h=>of_decide_eq_true (List.mem_filter.mp h).2,
    fun h=>List.mem_filter.mpr ⟨subset a h,decide_eq_true h⟩⟩

/-- A sorted witness for the seventh line is obtained by filtering the previous
six-line point types. Its existence follows from membership and pointwise
linearity; no previously chosen enumeration order is required. -/
theorem geometry_plan_coverage (core counts actual : List Nat)
    (hc : core∈cores) (fits : Fits (degrees core) counts)
    (sites : (baseSites core counts).length≤13)
    (costCap : spentCost core counts+2≤23)
    (allowedDistinct : (options core counts).Nodup)
    (markedDistinct : (splitColumns actual).marked.Nodup)
    (inOptions : ∀ p∈(splitColumns actual).marked,p∈options core counts)
    (disjoint : ∀ a∈(splitColumns actual).marked,∀ b∈(splitColumns actual).marked,
      a≠b → a &&& b=0)
    (unmarked : (baseSites core counts).Perm
      ((splitColumns actual).marked++(splitColumns actual).unmarked))
    (newPoints : outside core counts = (splitColumns actual).newPoints)
    (lo : 3≤(splitColumns actual).marked.length+(splitColumns actual).newPoints)
    (hi : (splitColumns actual).marked.length+(splitColumns actual).newPoints≤5)
    (budget : spentCost core counts+
      cost ((splitColumns actual).marked.length+(splitColumns actual).newPoints)≤23) :
    ∃ cols∈sevenColumns,cols.Perm actual := by
  let marked := (splitColumns actual).marked
  let choice := normalizeSelection (options core counts) marked
  have perm : choice.Perm marked := normalized_selection _ _ allowedDistinct markedDistinct inOptions
  have nd : choice.Nodup := allowedDistinct.filter _
  have pairwise : choice.Pairwise (fun a b => a &&& b=0) := by
    apply nd.imp_of_mem
    intro a b ha hb ne
    exact disjoint a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) ne
  have len : choice.length+outside core counts = marked.length+(splitColumns actual).newPoints := by
    rw [perm.length_eq,newPoints]
  refine ⟨promoted core counts choice,?_,?_⟩
  · apply plan_visited core counts choice hc fits sites costCap List.filter_sublist pairwise
    · rwa [len]
    · rwa [len]
    · rwa [len]
  · exact promoted_matches core counts choice actual perm
      (unmarked.trans (perm.symm.append_right _)) newPoints

end E19Seven
#print axioms E19Seven.geometry_plan_coverage
