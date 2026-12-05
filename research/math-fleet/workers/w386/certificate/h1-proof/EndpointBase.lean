import FiniteRules

/-! Ordered geometric resolution interpreted as equality of the actual Boolean atom values. -/
namespace W386Endpoint
open W40Coloring W40Atoms W40Rules

def Denied (v : Atom → Bool) : AtomClause → Prop
  | [] => False
  | (a,b)::xs => v a = !b → Denied v xs

theorem fromClause {v : Atom → Bool} (r : AtomClause)
    (s : W93Sem.clauseEval v r = true) : Denied v r := by
  induction r with
  | nil => simp [W93Sem.clauseEval] at s
  | cons head xs ih =>
    rcases head with ⟨a,b⟩
    intro opposite
    apply ih
    have bad : (v a == b) = false := by cases b <;> simp_all
    simpa [W93Sem.clauseEval,bad] using s

theorem force {x b : Bool} (impossible : x = !b → False) : x=b := by
  cases x <;> cases b <;> simp_all

def Rules (v : Atom → Bool) (u : List W40Rules.Unit) : Prop :=
  ∀ r : Rule, r.Valid u → Denied v r.clause

theorem rules {g : Coloring} {u : List W40Rules.Unit} (hp : Packet g)
    (hn : ¬Outcome g) (hu : UnitsHold g u) : Rules (atomValue g) u :=
  fun r valid => fromClause _ (clause_sound hp hn hu valid)

end W386Endpoint
