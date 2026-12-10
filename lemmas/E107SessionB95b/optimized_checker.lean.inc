/- Trie-backed replay. Every stored clause retains its original Fleet107
   semantics. Invalid/missing reads are tautologies.
   Session sess-20261210-0027-b95b. -/

namespace E107Optimized.Resolution

open Fleet107

abbrev DB := PArray Clause

def Valid (v : Nat → Bool) (db : DB) : Prop :=
  PArray.All (fun c => c.Holds v) db

def read (db : DB) (i : Nat) : Clause := (db.get? i).getD taut

theorem holds_read {v : Nat → Bool} {db : DB} (hd : Valid v db) (i : Nat) :
    (read db i).Holds v := by
  cases h : db.get? i with
  | none => simpa [read, h] using holds_taut v
  | some c =>
      have hc := PArray.all_get hd i c h
      simpa [read, h] using hc

def withParents (db : DB) : Clause → List Nat → Clause
  | a, [] => a
  | a, i :: rest => withParents db (a.resolve (read db i)) rest

theorem holds_parents {v : Nat → Bool} {db : DB} (hd : Valid v db)
    (parents : List Nat) (a : Clause) (ha : a.Holds v) :
    (withParents db a parents).Holds v := by
  induction parents generalizing a with
  | nil => exact ha
  | cons i rest ih => exact ih _ (Clause.holds_resolve ha (holds_read hd i))

def next (db : DB) (step : Step) : DB :=
  db.push ((withParents db (read db step.first) step.rest).both step.weaken)

theorem valid_next {v : Nat → Bool} {db : DB} (hd : Valid v db) (step : Step) :
    Valid v (next db step) :=
  PArray.all_push hd
    (Clause.holds_both_left _ (holds_parents hd step.rest _ (holds_read hd step.first)))

def replay (db : DB) : List Step → DB
  | [] => db
  | step :: rest => replay (next db step) rest

theorem valid_replay {v : Nat → Bool} (steps : List Step) (db : DB)
    (hd : Valid v db) : Valid v (replay db steps) := by
  induction steps generalizing db with
  | nil => exact hd
  | cons step rest ih => exact ih _ (valid_next hd step)

def traceChecks (db : DB) (steps : List Step) : Bool :=
  decide (read (replay db steps) (db.size + steps.length - 1) = empty)

theorem traceChecks_sound {v : Nat → Bool} (db : DB) (steps : List Step)
    (ok : traceChecks db steps = true) : ¬ Valid v db := by
  intro hd
  have eq : read (replay db steps) (db.size + steps.length - 1) = empty :=
    of_decide_eq_true ok
  exact no_empty (eq ▸ holds_read (valid_replay steps db hd) (db.size + steps.length - 1))

def appendArray (db : DB) (clauses : Array Clause) : DB :=
  clauses.toList.foldl PArray.push db

theorem valid_appendArray {v : Nat → Bool} {db : DB} (hd : Valid v db)
    {clauses : Array Clause} (hc : Fleet107.Valid v clauses) :
    Valid v (appendArray db clauses) := by
  apply PArray.all_fold_push clauses.toList db hd
  intro c hm
  exact hc c (Array.mem_toList_iff.mp hm)

theorem valid_ofArray {v : Nat → Bool} {clauses : Array Clause}
    (hc : Fleet107.Valid v clauses) : Valid v (PArray.ofArray clauses) := by
  apply PArray.all_ofList clauses.toList
  intro c hm
  exact hc c (Array.mem_toList_iff.mp hm)

def caseDB (db : DB) (units : List Nat) : DB :=
  appendArray db (OMA.E107TraceSolver.caseDB #[] units)

theorem valid_of_array_case {v : Nat → Bool} {base : Array Clause} {units : List Nat}
    (hd : Fleet107.Valid v (OMA.E107TraceSolver.caseDB base units)) :
    Valid v (caseDB (PArray.ofArray base) units) := by
  apply valid_appendArray
  · apply valid_ofArray
    intro c hc
    apply hd c
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append]
    exact Or.inl hc
  · intro c hc
    apply hd c
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append] at hc ⊢
    rcases hc with h | h
    · simp at h
    · exact Or.inr h

theorem valid_more {v : Nat → Bool} (db : DB) (hd : Valid v db)
    (pairs : List (Nat × Bool)) (hp : ∀ p ∈ pairs, v p.1 = p.2) :
    Valid v (caseDB db (pairs.map (fun p => OMA.E107TraceSolver.code p.1 p.2))) := by
  apply valid_appendArray hd
  apply OMA.E107TraceSolver.valid_more #[] _ pairs hp
  intro c hc
  simp at hc

end E107Optimized.Resolution
