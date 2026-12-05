import KernelBridge

namespace W117ClauseAppend

theorem eval_of_sound (base : Green17Bridge.CNF Nat) (rows : List (Green17Bridge.CNF.Clause Nat))
    (f : Nat → Bool) (sound : base.eval f = true → ∀ c ∈ rows, Green17Bridge.CNF.Clause.eval f c = true) :
    (⟨base.clauses ++ rows.toArray⟩ : Green17Bridge.CNF Nat).eval f = base.eval f := by
  change (base.clauses ++ rows.toArray).all (Green17Bridge.CNF.Clause.eval f) = base.eval f
  rw [Array.all_append, List.all_toArray]
  change (base.eval f && rows.all (Green17Bridge.CNF.Clause.eval f)) = base.eval f
  cases he : base.eval f with
  | false => rfl
  | true => exact List.all_eq_true.mpr (sound he)

end W117ClauseAppend
#print axioms W117ClauseAppend.eval_of_sound
