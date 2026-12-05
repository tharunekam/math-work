import KernelBridge

namespace W117ClauseAppend

private theorem all_append_of_sound {α : Type} (base : Array α) (rows : List α) (p : α → Bool)
    (guard : base.all p = true → ∀ c ∈ rows, p c = true) :
    (base ++ rows.toArray).all p = base.all p := by
  rw [Array.all_append]
  cases he : base.all p with
  | false => rfl
  | true =>
    show rows.toArray.all p = true
    exact (List.all_toArray (l := rows) (p := p)).trans (List.all_eq_true.mpr (guard he))

theorem eval_of_sound (base : Green17Bridge.CNF Nat) (rows : List (Green17Bridge.CNF.Clause Nat))
    (f : Nat → Bool) (sound : base.eval f = true → ∀ c ∈ rows, Green17Bridge.CNF.Clause.eval f c = true) :
    (⟨base.clauses ++ rows.toArray⟩ : Green17Bridge.CNF Nat).eval f = base.eval f :=
  all_append_of_sound base.clauses rows (Green17Bridge.CNF.Clause.eval f) sound

end W117ClauseAppend
#print axioms W117ClauseAppend.eval_of_sound
