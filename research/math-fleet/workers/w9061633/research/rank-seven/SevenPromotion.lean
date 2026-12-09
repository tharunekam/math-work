import SevenInput

namespace E19Seven

/-- Mark each selected occurrence by adding the seventh row's bit. The
selected occurrences may be chosen in any order, including when several
point columns have the same one-bit signature. -/
theorem move_selected (selected base unmarked : List Nat)
    (split : base.Perm (selected ++ unmarked)) :
    (selected.foldl (fun xs m => (64+m)::xs.erase m) base).Perm
      (selected.map (64+·) ++ unmarked) := by
  induction selected generalizing base unmarked with
  | nil => simpa using split
  | cons m ms ih =>
    have cut : (base.erase m).Perm (ms++unmarked) := by
      simpa using split.erase m
    have updated : ((64+m)::base.erase m).Perm (ms++(64+m)::unmarked) :=
      (cut.cons (64+m)).trans List.perm_middle.symm
    exact (ih _ _ updated).trans List.perm_middle

/-- A full seven-bit point column is either a marked base point, an
unmarked base point, or a new point of the seventh line. -/
structure ColumnSplit where
  marked : List Nat
  unmarked : List Nat
  newPoints : Nat

def splitColumns : List Nat → ColumnSplit
  | [] => ⟨[],[],0⟩
  | p::ps =>
    let s := splitColumns ps
    if p<64 then ⟨s.marked,p::s.unmarked,s.newPoints⟩
    else if p=64 then ⟨s.marked,s.unmarked,s.newPoints+1⟩
    else ⟨(p-64)::s.marked,s.unmarked,s.newPoints⟩

theorem split_columns_sound (cols : List Nat) :
    cols.Perm ((splitColumns cols).marked.map (64+·) ++
      ((splitColumns cols).unmarked ++ List.replicate (splitColumns cols).newPoints 64)) := by
  induction cols with
  | nil => exact List.Perm.refl []
  | cons p ps ih =>
    by_cases lo : p<64
    · simp only [splitColumns,if_pos lo]
      exact (ih.cons p).trans List.perm_middle.symm
    · by_cases eq : p=64
      · subst p
        simp only [splitColumns,if_neg lo,if_pos rfl,List.replicate_succ]
        exact (ih.cons 64).trans
          (List.perm_middle.symm.trans
            (List.perm_middle.symm.append_left _))
      · have e : 64+(p-64)=p := by omega
        simpa only [splitColumns,if_neg lo,if_neg eq,List.map_cons,List.cons_append,e] using ih.cons p

/-- The planner's promoted columns are precisely the actual multiset,
once its base columns, marked columns, and unused points are identified. -/
theorem promoted_matches (core counts selected actual : List Nat)
    (choose : selected.Perm (splitColumns actual).marked)
    (base : (baseSites core counts).Perm (selected ++ (splitColumns actual).unmarked))
    (newPoints : outside core counts = (splitColumns actual).newPoints) :
    (promoted core counts selected).Perm actual := by
  unfold promoted
  apply (List.mergeSort_perm _ _).trans
  rw [newPoints]
  have moved := move_selected selected _ _ base
  have marked := ((choose.map (64+·)).append_right (splitColumns actual).unmarked)
  have both := (moved.trans marked).append_right (List.replicate (splitColumns actual).newPoints 64)
  apply both.trans
  rw [List.append_assoc]
  exact (split_columns_sound actual).symm

end E19Seven
#print axioms E19Seven.promoted_matches
