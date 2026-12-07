module
public import Std.Sat.CNF.Basic
public section
namespace Erdos132.SparseRUPLogic
open Std.Sat

/-- A clause as the curried refutation of the opposite Boolean facts. -/
@[expose] def clause (v : Nat → Bool) : List Nat → Prop
  | [] => False
  | x::xs => (v (x/2) = decide (x%2=0)) → clause v xs

@[expose] def literal (x : Nat) : Literal Nat := (x/2, !(decide (x%2=0)))

theorem clause_iff (v : Nat → Bool) (xs : List Nat) :
    clause v xs ↔ CNF.Clause.eval v (xs.map literal) = true := by
  induction xs with
  | nil => simp [clause]
  | cons x xs ih =>
    simp only [clause,List.map_cons,CNF.Clause.eval_cons,literal,ih]
    cases v (x/2) <;> cases decide (x%2=0) <;> simp

@[expose] def formula (n : Nat) (input : Nat → List Nat) : CNF Nat :=
  ⟨Array.ofFn (fun i : Fin n => (input i.val).map literal)⟩

theorem unsat_of_clauses {n : Nat} {input : Nat → List Nat}
    (h : ∀ v : Nat → Bool, ¬ (∀ i, i < n → clause v (input i))) :
    (formula n input).Unsat := by
  intro v
  cases ev : (formula n input).eval v with
  | false => rfl
  | true =>
    exfalso
    apply h v
    intro i hi
    apply (clause_iff v (input i)).mpr
    have bound : i < (formula n input).clauses.size := by simpa [formula] using hi
    have each := Array.all_eq_true.mp ev i bound
    simpa [formula] using each

end Erdos132.SparseRUPLogic
#print axioms Erdos132.SparseRUPLogic.unsat_of_clauses
