/- Lazy original clauses and persistent learned clauses. Original clauses are
   demanded only when a resolution step reads them. Every read is covered by
   the same Fleet107 validity predicate; missing learned clauses are tautologies.
   Session sess-20261210-0027-b95b. -/

namespace E107Optimized.LazyResolution

open Fleet107

structure DB where
  baseSize : Nat
  baseRead : Nat → Clause
  learned : PArray Clause := PArray.empty

def DB.size (db : DB) : Nat := db.baseSize + db.learned.size

def DB.push (db : DB) (c : Clause) : DB := { db with learned := db.learned.push c }

def Valid (v : Nat → Bool) (db : DB) : Prop :=
  (∀ i, i < db.baseSize → (db.baseRead i).Holds v) ∧
  PArray.All (fun c => c.Holds v) db.learned

def read (db : DB) (i : Nat) : Clause :=
  if i < db.baseSize then db.baseRead i
  else (db.learned.get? (i - db.baseSize)).getD taut

theorem holds_read {v : Nat → Bool} {db : DB} (hd : Valid v db) (i : Nat) :
    (read db i).Holds v := by
  by_cases hi : i < db.baseSize
  · simpa [read, hi] using hd.1 i hi
  · cases h : db.learned.get? (i - db.baseSize) with
    | none => simpa [read, hi, h] using holds_taut v
    | some c =>
        have hc := PArray.all_get hd.2 (i - db.baseSize) c h
        simpa [read, hi, h] using hc

theorem valid_push {v : Nat → Bool} {db : DB} (hd : Valid v db)
    {c : Clause} (hc : c.Holds v) : Valid v (db.push c) :=
  ⟨hd.1, PArray.all_push hd.2 hc⟩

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
  valid_push hd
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

def ofArray (clauses : Array Clause) : DB :=
  ⟨clauses.size, Fleet107.readClause clauses, PArray.empty⟩

theorem valid_ofArray {v : Nat → Bool} {clauses : Array Clause}
    (hc : Fleet107.Valid v clauses) : Valid v (ofArray clauses) :=
  ⟨fun i _ => Fleet107.holds_read hc i, PArray.all_empty _⟩

def ofReader (count : Nat) (reader : Nat → Clause) : DB :=
  ⟨count, reader, PArray.empty⟩

theorem valid_ofReader {v : Nat → Bool} {count : Nat} {reader : Nat → Clause}
    (hc : ∀ i, i < count → (reader i).Holds v) : Valid v (ofReader count reader) :=
  ⟨hc, PArray.all_empty _⟩

def appendArray (db : DB) (clauses : Array Clause) : DB :=
  clauses.toList.foldl DB.push db

theorem valid_fold_push {v : Nat → Bool} (clauses : List Clause) (db : DB)
    (hd : Valid v db) (hc : ∀ c ∈ clauses, c.Holds v) :
    Valid v (clauses.foldl DB.push db) := by
  induction clauses generalizing db with
  | nil => exact hd
  | cons c rest ih =>
      apply ih (db.push c)
      · exact valid_push hd (hc c (by simp))
      · intro d hm
        exact hc d (by simp [hm])

theorem valid_appendArray {v : Nat → Bool} {db : DB} (hd : Valid v db)
    {clauses : Array Clause} (hc : Fleet107.Valid v clauses) :
    Valid v (appendArray db clauses) := by
  apply valid_fold_push clauses.toList db hd
  intro c hm
  exact hc c (Array.mem_toList_iff.mp hm)

def caseDB (db : DB) (units : List Nat) : DB :=
  appendArray db (OMA.E107TraceSolver.caseDB #[] units)

theorem valid_of_array_case {v : Nat → Bool} {base : Array Clause} {units : List Nat}
    (hd : Fleet107.Valid v (OMA.E107TraceSolver.caseDB base units)) :
    Valid v (caseDB (ofArray base) units) := by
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

theorem valid_of_reader_case {v : Nat → Bool} {base : Array Clause} {units : List Nat}
    {count : Nat} {reader : Nat → Clause}
    (hd : Fleet107.Valid v (OMA.E107TraceSolver.caseDB base units))
    (eq : (List.range count).map reader = base.toList) :
    Valid v (caseDB (ofReader count reader) units) := by
  apply valid_appendArray
  · apply valid_ofReader
    intro i hi
    have hm : reader i ∈ (List.range count).map reader :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    rw [eq] at hm
    apply hd (reader i)
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append]
    exact Or.inl (Array.mem_toList_iff.mp hm)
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

end E107Optimized.LazyResolution
