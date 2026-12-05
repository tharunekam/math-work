import ResidualCases

namespace Green17Bridge

def renameLiterals (φ : Nat → Nat) (c : List (Literal Nat)) : List (Literal Nat) :=
  c.map (fun l => (φ l.1, l.2))

theorem eval_renameLiterals (φ : Nat → Nat) (f : Nat → Bool) (c : CNF.Clause Nat) :
    (renameLiterals φ c).eval f = c.eval (fun i => f (φ i)) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [renameLiterals, List.map_cons, CNF.Clause.eval_cons] at ih ⊢
    rw [ih]

theorem matches_renameLiterals (φ : Nat → Nat) (f : Nat → Bool) (c : List (Literal Nat)) :
    MatchesCube f (renameLiterals φ c) ↔ MatchesCube (fun i => f (φ i)) c := by
  constructor
  · intro hm l hl
    exact hm (φ l.1, l.2) (List.mem_map.mpr ⟨l, hl, rfl⟩)
  · intro hm x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact hm l hl

/-- A checked small geometric formula can be reused wherever its clauses map to satisfied clauses. -/
theorem transport_exclusion (source : CNF Nat) (cube : List (Literal Nat)) (φ : Nat → Nat)
    (excluded : ∀ g, source.eval g = true → MatchesCube g cube → False)
    (f : Nat → Bool) (images : ∀ c ∈ source.clauses, (renameLiterals φ c).eval f = true)
    (guard : MatchesCube f (renameLiterals φ cube)) : False := by
  apply excluded (fun i => f (φ i)) _ ((matches_renameLiterals φ f cube).mp guard)
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  rw [← eval_renameLiterals φ f c]
  exact images c hc

end Green17Bridge

#print axioms Green17Bridge.transport_exclusion
