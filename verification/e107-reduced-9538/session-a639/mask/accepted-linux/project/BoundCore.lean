import Bridge

/- A numerical projection only. The original certificate, solver, and geometry authors retain all credits.
Session sess-20261210-0027-b95b. The packed-equality hypothesis is discharged by the assembled proof. -/

namespace Fleet107

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

theorem Clause.holds_both_left {a : Clause} (b : Clause) {v} (h : a.Holds v) :
    (a.both b).Holds v := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩
  · exact ⟨i, Or.inr ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ ((1 : Nat) <<< p)) ||| b.pos, a.neg ||| (b.neg ^^^ ((1 : Nat) <<< p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

def pivotSearch : Nat → Nat → Nat → Nat
  | 0, _, offset => offset
  | fuel + 1, mask, offset =>
      let shift := (1 : Nat) <<< fuel
      let high := mask >>> shift
      if high == 0 then pivotSearch fuel mask offset
      else pivotSearch fuel high (offset + shift)

def pivotIndex (mask : Nat) : Nat := pivotSearch 11 mask 0

def Clause.resolve (a b : Clause) : Clause :=
  let forward := a.pos &&& b.neg
  if forward = 0 then b.cut a (pivotIndex (b.pos &&& a.neg))
  else a.cut b (pivotIndex forward)

theorem Clause.holds_resolve {a b : Clause} {v} (ha : a.Holds v) (hb : b.Holds v) :
    (a.resolve b).Holds v := by
  by_cases zero : a.pos &&& b.neg = 0
  · simpa only [resolve, zero, if_true] using holds_cut (pivotIndex (b.pos &&& a.neg)) hb ha
  · simpa only [resolve, zero, if_false] using holds_cut (pivotIndex (a.pos &&& b.neg)) ha hb

def taut : Clause := ⟨1, 1⟩

theorem holds_taut (v : Nat → Bool) : taut.Holds v := by
  refine ⟨0, ?_⟩
  cases v 0 <;> decide

def readClause (db : Array Clause) (id : Nat) := db[id]?.getD taut

def Valid (v : Nat → Bool) (db : Array Clause) := ∀ c ∈ db, c.Holds v

theorem holds_read {db : Array Clause} {v} (h : Valid v db) (id : Nat) :
    (readClause db id).Holds v := by
  by_cases hi : id < db.size
  · simpa [readClause, Array.getElem?_eq_getElem hi] using h db[id] (Array.getElem_mem hi)
  · simpa [readClause, Array.getElem?_eq_none (by omega : db.size ≤ id)] using holds_taut v

def withParents (db : Array Clause) : Clause → List Nat → Clause
  | a, [] => a
  | a, i :: is => withParents db (a.resolve (readClause db i)) is

theorem holds_parents {db : Array Clause} {v} (hd : Valid v db)
    (is : List Nat) (a : Clause) (ha : a.Holds v) : (withParents db a is).Holds v := by
  induction is generalizing a with
  | nil => exact ha
  | cons i is ih => exact ih _ (Clause.holds_resolve ha (holds_read hd i))

structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause

def next (db : Array Clause) (s : Step) : Array Clause :=
  db.push ((withParents db (readClause db s.first) s.rest).both s.weaken)

theorem valid_next {db : Array Clause} {v} (hd : Valid v db) (s : Step) : Valid v (next db s) := by
  intro c hc
  rcases Array.mem_push.mp hc with h | h
  · exact hd c h
  · subst c
    exact Clause.holds_both_left _ (holds_parents hd s.rest _ (holds_read hd s.first))

def replay (db : Array Clause) : List Step → Array Clause
  | [] => db
  | s :: ss => replay (next db s) ss

theorem valid_replay {v} (ss : List Step) (db : Array Clause) (hd : Valid v db) :
    Valid v (replay db ss) := by
  induction ss generalizing db with
  | nil => exact hd
  | cons s ss ih => exact ih _ (valid_next hd s)

def empty : Clause := ⟨0, 0⟩

theorem no_empty {v} : ¬ empty.Holds v := by
  simp [empty, Clause.Holds]

theorem refute {v} (db : Array Clause) (ss : List Step) (id : Nat)
    (h : readClause (replay db ss) id = empty) : ¬ Valid v db := by
  intro hd
  exact no_empty (h ▸ holds_read (valid_replay ss _ hd) id)

end Fleet107

namespace E107Optimized

inductive Trie (α : Type) where
  | nil
  | node (value : Option α) (left right : Trie α)
  deriving Inhabited

namespace Trie

def lookup : Trie α → Nat → Option α
  | .nil, _ => none
  | .node value _ _, 0 => value
  | .node _ left right, i + 1 =>
      if i % 2 = 0 then lookup left (i / 2)
      else lookup right (i / 2)

def insert : Nat → Trie α → Nat → α → Trie α
  | 0, tree, _, _ => tree
  | fuel + 1, tree, i, value =>
      let parts : Option α × Trie α × Trie α := match tree with
        | .nil => (none, .nil, .nil)
        | .node old left right => (old, left, right)
      match i with
      | 0 => .node (some value) parts.2.1 parts.2.2
      | j + 1 =>
          if j % 2 = 0 then
            .node parts.1 (insert fuel parts.2.1 (j / 2) value) parts.2.2
          else
            .node parts.1 parts.2.1 (insert fuel parts.2.2 (j / 2) value)

/-- Existing branches are updated by structural recursion; only a new branch
needs an explicit fuel bound. All array updates preserve stored-value validity. -/
def update : Trie α → Nat → α → Trie α
  | .nil, i, value => insert (Nat.log2 (i + 1) + 1) .nil i value
  | .node _ left right, 0, value => .node (some value) left right
  | .node old left right, i + 1, value =>
      if i % 2 = 0 then .node old (update left (i / 2) value) right
      else .node old left (update right (i / 2) value)

def uniform : Nat → Nat → α → Trie α
  | 0, _, _ => .nil
  | _ + 1, 0, _ => .nil
  | fuel + 1, n + 1, value =>
      .node (some value) (uniform fuel ((n + 1) / 2) value)
        (uniform fuel (n / 2) value)

def All (P : α → Prop) : Trie α → Prop
  | .nil => True
  | .node value left right =>
      (∀ x, value = some x → P x) ∧ All P left ∧ All P right

theorem all_lookup {P : α → Prop} (tree : Trie α)
    (h : All P tree) (i : Nat) (x : α) (hx : lookup tree i = some x) : P x := by
  induction tree generalizing i with
  | nil => simp [lookup] at hx
  | node value left right ihl ihr =>
      cases i with
      | zero => exact h.1 x hx
      | succ i =>
          simp only [lookup] at hx
          split at hx
          · exact ihl h.2.1 (i / 2) hx
          · exact ihr h.2.2 (i / 2) hx

theorem all_insert {P : α → Prop} (fuel : Nat) (tree : Trie α)
    (h : All P tree) (i : Nat) (value : α) (hv : P value) :
    All P (insert fuel tree i value) := by
  induction fuel generalizing tree i with
  | zero => exact h
  | succ fuel ih =>
      cases tree with
      | nil =>
          cases i with
          | zero =>
              refine ⟨?_, trivial, trivial⟩
              intro x hx
              cases hx
              exact hv
          | succ i =>
              simp only [insert]
              split
              · exact ⟨(by intro x hx; cases hx), ih .nil trivial _, trivial⟩
              · exact ⟨(by intro x hx; cases hx), trivial, ih .nil trivial _⟩
      | node old left right =>
          cases i with
          | zero =>
              refine ⟨?_, h.2.1, h.2.2⟩
              intro x hx
              cases hx
              exact hv
          | succ i =>
              simp only [insert]
              split
              · exact ⟨h.1, ih left h.2.1 _, h.2.2⟩
              · exact ⟨h.1, h.2.1, ih right h.2.2 _⟩

theorem all_update {P : α → Prop} (tree : Trie α) (h : All P tree)
    (i : Nat) (value : α) (hv : P value) : All P (update tree i value) := by
  induction tree generalizing i with
  | nil => exact all_insert _ .nil trivial i value hv
  | node old left right ihl ihr =>
      cases i with
      | zero =>
          refine ⟨?_, h.2.1, h.2.2⟩
          intro x hx
          cases hx
          exact hv
      | succ i =>
          simp only [update]
          split
          · exact ⟨h.1, ihl h.2.1 _, h.2.2⟩
          · exact ⟨h.1, h.2.1, ihr h.2.2 _⟩

end Trie

structure PArray (α : Type) where
  size : Nat := 0
  tree : Trie α := .nil
  deriving Inhabited

namespace PArray

def empty : PArray α := ⟨0, .nil⟩

def depth (i : Nat) : Nat := Nat.log2 (i + 1) + 1

def get? (a : PArray α) (i : Nat) : Option α :=
  if i < a.size then Trie.lookup a.tree i else none

def getD [Inhabited α] (a : PArray α) (i : Nat) : α :=
  (a.get? i).getD default

def setIfInBounds (a : PArray α) (i : Nat) (x : α) : PArray α :=
  if i < a.size then ⟨a.size, Trie.update a.tree i x⟩ else a

def push (a : PArray α) (x : α) : PArray α :=
  ⟨a.size + 1, Trie.update a.tree a.size x⟩

def replicate (n : Nat) (x : α) : PArray α :=
  ⟨n, Trie.uniform (depth n) n x⟩

def ofList (xs : List α) : PArray α := xs.foldl push empty

def ofArray (xs : Array α) : PArray α := ofList xs.toList

def collect (a : PArray α) : Nat → Nat → List α
  | 0, _ => []
  | count + 1, i =>
      match a.get? i with
      | none => collect a count (i + 1)
      | some x => x :: collect a count (i + 1)

def toList (a : PArray α) : List α := collect a a.size 0

def extract (a : PArray α) (start stop : Nat) : PArray α :=
  if start = 0 then ⟨min a.size stop, a.tree⟩
  else ofList (collect a (min a.size stop - start) start)

def isEmpty (a : PArray α) : Bool := a.size == 0

def All (P : α → Prop) (a : PArray α) : Prop := Trie.All P a.tree

theorem all_empty (P : α → Prop) : All P (empty : PArray α) := trivial

theorem all_push {P : α → Prop} {a : PArray α} (h : All P a)
    {x : α} (hx : P x) : All P (a.push x) :=
  Trie.all_update a.tree h a.size x hx

theorem all_get {P : α → Prop} {a : PArray α} (h : All P a)
    (i : Nat) (x : α) (hx : a.get? i = some x) : P x := by
  simp only [get?] at hx
  split at hx
  · exact Trie.all_lookup a.tree h i x hx
  · cases hx

theorem all_fold_push {P : α → Prop} (xs : List α) (a : PArray α)
    (ha : All P a) (hx : ∀ x ∈ xs, P x) : All P (xs.foldl push a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      apply ih (a.push x)
      · exact all_push ha (hx x (by simp))
      · intro y hy
        exact hx y (by simp [hy])

theorem all_ofList {P : α → Prop} (xs : List α) (hx : ∀ x ∈ xs, P x) :
    All P (ofList xs) := all_fold_push xs empty (all_empty P) hx

end PArray

end E107Optimized

namespace OMA.E107TraceSolver
open Fleet107
def caseDB (base : Array Clause) (units : List Nat) : Array Clause :=
  base ++ (units.map fun l => maskClause #[l]).toArray

end OMA.E107TraceSolver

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

end E107Optimized.LazyResolution
