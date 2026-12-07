import Std

namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem Clause.holds_both_left {a : Clause} (b : Clause) {v} (h : a.Holds v) :
    (a.both b).Holds v := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩
  · exact ⟨i, Or.inr ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

def pivotIndex (mask : Nat) : Nat := mask.log2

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
