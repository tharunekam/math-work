module
public import JoinedSegmentSplit

@[expose] public section

namespace W844MiddleSlice4_1.SegmentSplit

theorem block_append (x y A S P N : Nat) (ps qs : List Nat) (r m : Nat) :
    block x y A S P N (ps ++ qs) r m =
      let left := block x y A S P N ps r m
      if left.stopped then left else
        let right := block x y A S P N qs left.rough left.mask
        {right with total := left.total + right.total} := by
  induction ps generalizing r m with
  | nil => simp [block]
  | cons p ps ih =>
    simp only [List.cons_append, block]
    split
    · rfl
    · rw [ih]
      generalize block x y A S P N ps _ _ = left
      rcases left with ⟨rough, mask, value, stopped⟩
      cases stopped <;> simp [Int.add_assoc]

theorem block_join (x y A S P N : Nat) (ps qs : List Nat)
    (r0 m0 r1 m1 r2 m2 : Nat) (v1 v2 : Int)
    (first : block x y A S P N ps r0 m0 = ⟨r1,m1,v1,false⟩)
    (last : block x y A S P N qs r1 m1 = ⟨r2,m2,v2,false⟩) :
    block x y A S P N (ps ++ qs) r0 m0 = ⟨r2,m2,v1+v2,false⟩ := by
  rw [block_append, first]
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    congrArg (fun t : Result => {t with total := v1 + t.total}) last

end W844MiddleSlice4_1.SegmentSplit

#print axioms W844MiddleSlice4_1.SegmentSplit.block_append
#print axioms W844MiddleSlice4_1.SegmentSplit.block_join
