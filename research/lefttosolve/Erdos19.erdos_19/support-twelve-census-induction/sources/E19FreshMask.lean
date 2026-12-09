import E19Select

namespace E19FreshMask
open E19Select

private theorem fold_sites (xs : List Site) (acc x : Nat) :
    (xs.foldl (fun m a => m ||| (1 <<< a.2)) acc).testBit x = true ↔
      acc.testBit x = true ∨ x ∈ xs.map Prod.snd := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true_iff,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,List.map_cons,List.mem_cons]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ((old | atHead) | rest)
      · exact Or.inl old
      · exact Or.inr (Or.inl atHead.symm)
      · exact Or.inr (Or.inr rest)
    · rintro (old | atHead | rest)
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr atHead.symm)
      · exact Or.inr rest

theorem old_spec (chosen : List Site) (x : Nat) :
    (oldMask chosen).testBit x = true ↔ x ∈ chosen.map Prod.snd := by
  simpa only [oldMask,Nat.zero_testBit,Bool.false_eq_true,false_or] using fold_sites chosen 0 x

/-- The generated mask records exactly the selected occupied representatives
and the consecutive fresh vertices, including the empty fresh interval. -/
theorem withFresh_spec (width size : Nat) (chosen : List Site) (x : Nat) :
    (withFresh width size chosen).testBit x = true ↔
      x ∈ chosen.map Prod.snd ∨ (width ≤ x ∧ x < width + (size - chosen.length)) := by
  rw [withFresh,Nat.testBit_or,Bool.or_eq_true_iff,old_spec,Nat.testBit_shiftLeft,
    Bool.and_eq_true_iff,Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨lo,by omega⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lo,by omega⟩

/-- If the point bijection sends a new block to the prescribed representatives
and initial interval of unused points, reconstruction gives exactly the census
candidate for this selection, bit for bit. -/
theorem exact_candidate (mask width size : Nat) (chosen : List Site)
    (normalized : ∀ x, mask.testBit x = true ↔
       x ∈ chosen.map Prod.snd ∨ (width ≤ x ∧ x < width + (size - chosen.length))) :
    mask = withFresh width size chosen := by
  exact Nat.eq_of_testBit_eq (fun x => Bool.eq_iff_iff.mpr
    ((normalized x).trans (withFresh_spec width size chosen x).symm))

end E19FreshMask
#print axioms E19FreshMask.withFresh_spec
#print axioms E19FreshMask.exact_candidate
