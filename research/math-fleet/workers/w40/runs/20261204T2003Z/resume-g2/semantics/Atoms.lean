import CanonicalCNF
namespace W40Atoms

theorem encode_injective : ∀ ⦃a b : Atom⦄, encode a = encode b → a = b := by
  intro first second heq
  rcases first with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        change a.val = x.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change b.val = y.val
          omega
        · apply Fin.ext
          change c.val = z.val
          omega
    · dsimp [encode] at heq
      omega
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      omega
    · dsimp [encode] at heq
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change k.val = j.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change a.val = x.val
          omega
        · apply Fin.ext
          change b.val = y.val
          omega

noncomputable def decode (n : Nat) : Atom := by
  classical
  exact if h : ∃ a : Atom, encode a = n then h.choose else .inl (0,0,0)

theorem decode_encode (a : Atom) : decode (encode a) = a := by
  classical
  have h : ∃ x : Atom, encode x = encode a := ⟨a,rfl⟩
  simp only [decode, dif_pos h]
  exact encode_injective h.choose_spec

noncomputable def model (values : Atom → Bool) (n : Nat) : Bool := values (decode n)

theorem model_encode (values : Atom → Bool) (a : Atom) :
    model values (encode a) = values a := by
  simp only [model, decode_encode]

def encodeClause (c : List (Atom × Bool)) : Std.Sat.CNF.Clause Nat :=
  c.map fun l => (encode l.1, l.2)

theorem clause_eval (values : Atom → Bool) (c : List (Atom × Bool)) :
    Std.Sat.CNF.Clause.eval (model values) (encodeClause c) =
      Std.Sat.CNF.Clause.eval values c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp only [encodeClause, List.map_cons, Std.Sat.CNF.Clause.eval_cons,
      model_encode] at *
    exact congrArg (fun b => (values l.1 == l.2) || b) ih

end W40Atoms
