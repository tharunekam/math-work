import Formula204
import PackedClauses
import PackedTable

/-! Renumber the variables of each RUP certificate page and transfer the checked clauses to the original variables. -/

namespace Green17Renamed204
open Std.Sat Green17Prefix204 Green17PackedRup

def rename (emb : Nat → Nat) (clause : CNF.Clause Nat) : CNF.Clause Nat :=
  clause.map fun lit => (emb lit.1, lit.2)

theorem eval_rename (emb : Nat → Nat) (f : Nat → Bool) (clause : CNF.Clause Nat) :
    (rename emb clause).eval f = clause.eval (fun v => f (emb v)) := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
    change ((f (emb lit.1) == lit.2) || (rename emb rest).eval f) =
      ((f (emb lit.1) == lit.2) || CNF.Clause.eval (fun v => f (emb v)) rest)
    rw [ih]

structure Fact where
  clause : CNF.Clause Nat
  sound : ∀ f : Nat → Bool, LocalModel f → clause.eval (assignment f)=true

def fromClause (c : CheckedClause) : Fact := ⟨c.clause,c.sound⟩

def fallback : Fact := fromClause (zeroClause 0)

def atRow (rows : Array (CNF.Clause Nat)) (i : Nat) := rows[i]?.getD []

def database (initial results : Array (CNF.Clause Nat)) (first i : Nat) : Nat :=
  if i<first then mask (atRow initial i) else mask (atRow results (i-first))

theorem page_output (emb : Nat → Nat) (initial results : Array (CNF.Clause Nat))
    (hints : Nat → List Nat) (first last : Nat)
    (checks : ∀ i, first≤i → i≤last → step (database initial results first) hints i=true)
    (f : Nat → Bool) (inputs : ∀ i, i<first → (rename emb (atRow initial i)).eval f=true)
    (j : Nat) (upper : first+j≤last) : (rename emb (atRow results j)).eval f=true := by
  let v := fun i => f (emb i)
  have base (i : Nat) (hi : i<first) : Satisfied (truth v) (database initial results first i) := by
    rw [database,if_pos hi]
    exact (mask_iff v _).mpr (by simpa [v,eval_rename] using inputs i hi)
  have all := through (database initial results first) hints first last (truth v) (truth_opposite v) base checks (first+j) upper
  rw [database,if_neg (by omega : ¬ first+j<first),Nat.add_sub_cancel_left] at all
  rw [eval_rename]
  exact (mask_iff v _).mp all

#print axioms eval_rename
#print axioms page_output
end Green17Renamed204
