import Init

namespace W40Certificate
abbrev CNF.Clause (α : Type) := List (α × Bool)
structure CNF (α : Type) where
  clauses : Array (CNF.Clause α)

def CNF.Clause.eval (v : α → Bool) (c : CNF.Clause α) : Bool :=
  c.any fun (k, b) => v k == b

def CNF.Sat (v : α → Bool) (f : CNF α) : Prop :=
  f.clauses.all (CNF.Clause.eval v) = true
end W40Certificate
