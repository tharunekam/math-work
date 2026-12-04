import Mathlib

namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

def point (n : Nat) : Point := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def encode : Atom → Nat
  | .inl (a, b, c) => a.val * 256 + b.val * 16 + c.val
  | .inr (k, a, b) => 4096 + k.val * 256 + a.val * 16 + b.val

def decode (n : Nat) : Atom :=
  if n < 4096 then
    .inl (point (n / 256), point (n / 16), point n)
  else
    let m := n - 4096
    .inr (tag (m / 256), point (m / 16), point m)

theorem decode_encode (a : Atom) : decode (encode a) = a := by
  rcases a with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · have hlt : a.val * 256 + b.val * 16 + c.val < 4096 := by omega
    simp only [encode, decode]
    split_ifs with hcase
    · apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        dsimp [point]
        omega
      · apply Prod.ext
        · apply Fin.ext
          dsimp [point]
          omega
        · apply Fin.ext
          dsimp [point]
          omega
    · exact (hcase hlt).elim
  · have hge : ¬ 4096 + k.val * 256 + a.val * 16 + b.val < 4096 := by omega
    simp only [encode, decode]
    split_ifs with hcase
    · exact (hge hcase).elim
    · apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        dsimp [tag]
        omega
      · apply Prod.ext
        · apply Fin.ext
          dsimp [point]
          omega
        · apply Fin.ext
          dsimp [point]
          omega

theorem encode_injective : Function.Injective encode := by
  intro a b hab
  simpa only [decode_encode] using congrArg decode hab

def model (values : Atom → Bool) (n : Nat) : Bool := values (decode n)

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
