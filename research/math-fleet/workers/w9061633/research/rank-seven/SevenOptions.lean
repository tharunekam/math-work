import SevenInput

namespace E19Seven

private theorem selectable_sublist (indices counts : List Nat) :
    (indices.filterMap (fun i => if 0<counts[i]! then some (2^i) else none)).Sublist
      (indices.map fun i => 2^i) := by
  induction indices with
  | nil => exact List.Sublist.refl []
  | cons a xs ih =>
    by_cases h : 0<counts[a]!
    · simp only [List.filterMap_cons,if_pos h,List.map_cons]
      exact ih.cons_cons (2^a)
    · simp only [List.filterMap_cons,if_neg h,List.map_cons]
      exact ih.cons (2^a)

theorem options_distinct (core counts : List Nat) (nd : core.Nodup)
    (high : ∀ m∈core,m∈highSites) : (options core counts).Nodup := by
  let codes : List Nat := (List.range 6).map (fun i=>2^i)
  let parts := (List.range 6).filterMap (fun i=>if 0<counts[i]! then some (2^i) else none)
  have sub : parts.Sublist codes := selectable_sublist _ _
  have unique : codes.Nodup := by decide +kernel
  have dis : codes.all (fun p=>decide (p∉highSites))=true := by decide +kernel
  apply List.pairwise_append.mpr
  refine ⟨nd,unique.sublist sub,?_⟩
  intro a ha b hb same
  exact (of_decide_eq_true (List.all_eq_true.mp dis b (sub.subset hb))) (same ▸ high a ha)

theorem base_in_options (core counts : List Nat) :
    ∀ m∈baseSites core counts,m∈options core counts := by
  intro m hm
  obtain c|l:=List.mem_append.mp hm
  · exact List.mem_append_left _ c
  · obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp l
    obtain ⟨positive,equal⟩:=List.mem_replicate.mp hm
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨i,hi,?_⟩
    rw [if_pos (Nat.zero_lt_of_ne_zero positive),equal]

end E19Seven
#print axioms E19Seven.options_distinct
#print axioms E19Seven.base_in_options
