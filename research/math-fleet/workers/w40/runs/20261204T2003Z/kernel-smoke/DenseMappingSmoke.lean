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


namespace W40Dense

open W40Atoms

def choose (k : Nat) : List Point → List (List Point)
  | [] => if k = 0 then [[]] else []
  | x :: xs =>
    match k with
    | 0 => [[]]
    | n + 1 => (choose n xs).map (x :: ·) ++ choose (n + 1) xs

def points : List Point := (List.range 16).map W40Atoms.point

def triples : List Atom := (choose 3 points).filterMap fun xs =>
  match xs with
  | [a, b, c] => some (.inl (a, b, c))
  | _ => none

def auxiliaryAtoms : List Atom := (choose 2 points).flatMap fun xs =>
  match xs with
  | [a, b] => [.inr (3, a, b), .inr (2, a, b), .inr (1, a, b), .inr (4, a, b)]
  | _ => []

def forwardAtoms : Array Atom := (triples ++ auxiliaryAtoms).toArray
def forward (i : Nat) : Nat :=
  ((forwardAtoms.map W40Atoms.encode)[i]?).getD 0

def tripleRank (a b c : Point) : Nat :=
  (560 - (16 - a.val) * (15 - a.val) * (14 - a.val) / 6) +
  ((15 - a.val) * (14 - a.val) / 2 - (16 - b.val) * (15 - b.val) / 2) +
  (c.val - b.val - 1)

def pairRank (a b : Point) : Nat :=
  a.val * (31 - a.val) / 2 + (b.val - a.val - 1)

def denseIndex : Atom → Nat
  | .inl (a, b, c) => tripleRank a b c
  | .inr (k, a, b) =>
    560 + 4 * pairRank a b +
      (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

def supported : Atom → Prop
  | .inl (a, b, c) => a < b ∧ b < c
  | .inr (k, a, b) => a < b ∧ (k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4)

instance (a : Atom) : Decidable (supported a) := by
  cases a with
  | inl xs => exact inferInstanceAs (Decidable (_ ∧ _))
  | inr xs => exact inferInstanceAs (Decidable (_ ∧ _))

def relabelClause (mapping : Nat → Nat) (c : Std.Sat.CNF.Clause Nat) :
    Std.Sat.CNF.Clause Nat := c.map fun l => (mapping l.1, l.2)

def relabel (mapping : Nat → Nat) (f : Std.Sat.CNF Nat) : Std.Sat.CNF Nat :=
  { clauses := f.clauses.map (relabelClause mapping) }

theorem clause_eval_relabel (mapping : Nat → Nat) (values : Nat → Bool)
    (c : Std.Sat.CNF.Clause Nat) :
    Std.Sat.CNF.Clause.eval values (relabelClause mapping c) =
      Std.Sat.CNF.Clause.eval (values ∘ mapping) c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp only [relabelClause, List.map_cons, Std.Sat.CNF.Clause.eval_cons] at *
    rw [ih]
    rfl

theorem eval_relabel (mapping : Nat → Nat) (values : Nat → Bool)
    (f : Std.Sat.CNF Nat) :
    Std.Sat.CNF.eval values (relabel mapping f) =
      Std.Sat.CNF.eval (values ∘ mapping) f := by
  simp only [Std.Sat.CNF.eval, relabel, Array.all_map]
  apply congrArg (fun predicate => f.clauses.all predicate)
  funext c
  exact clause_eval_relabel mapping values c

theorem sat_of_relabel {mapping : Nat → Nat} {values : Nat → Bool}
    {f : Std.Sat.CNF Nat} (h : Std.Sat.CNF.Sat values (relabel mapping f)) :
    Std.Sat.CNF.Sat (values ∘ mapping) f := by
  simpa only [Std.Sat.CNF.Sat, eval_relabel] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem forward_denseIndex : ∀ a : Atom,
    supported a → forward (denseIndex a) = W40Atoms.encode a := by
  decide +kernel

end W40Dense

#print axioms W40Dense.sat_of_relabel
#print axioms W40Dense.forward_denseIndex
