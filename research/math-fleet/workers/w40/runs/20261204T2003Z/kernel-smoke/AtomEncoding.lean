import Mathlib

namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

def point (n : Nat) : Point := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def encode : Atom → Nat
  | .inl (a, b, c) => a.val * 256 + b.val * 16 + c.val
  | .inr (k, a, b) => 4096 + k.val * 256 + a.val * 16 + b.val

theorem encode_injective : Function.Injective encode := by
  intro first second heq
  rcases first with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        omega
      · apply Prod.ext
        · apply Fin.ext
          omega
        · apply Fin.ext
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
        omega
      · apply Prod.ext
        · apply Fin.ext
          omega
        · apply Fin.ext
          omega

noncomputable def decode : Nat → Atom := Function.invFun encode

theorem decode_encode (a : Atom) : decode (encode a) = a :=
  Function.leftInverse_invFun encode_injective a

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

#print axioms W40Atoms.decode_encode
#print axioms W40Atoms.clause_eval
