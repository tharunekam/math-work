import Init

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

namespace OMA.E107TraceSolver
open Fleet107

private abbrev RawClause := Array Nat
private def atD {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α := xs[i]?.getD default
private def opp (l : Nat) := l ^^^ 1
private def varId (l : Nat) := l / 2

private structure Machine where
  clauses : Array RawClause
  watches : Array (Array Nat)
  value : Array Nat
  level : Array Nat
  why : Array Nat
  trail : Array Nat := #[]
  bounds : Array Nat := #[]
  head : Nat := 0
  steps : Array Step := #[]
  sinceRestart : Nat := 0
  restartAt : Nat := 72
  restarts : Nat := 0

private def valueAt (s : Machine) (l : Nat) := atD s.value (varId l)

private def assign (s : Machine) (l reason : Nat) : Machine :=
  let v := varId l
  if valueAt s l != 0 then s else
    {s with value := s.value.setIfInBounds v l,
            level := s.level.setIfInBounds v s.bounds.size,
            why := s.why.setIfInBounds v reason,
            trail := s.trail.push l}

private def watch (s : Machine) (l i : Nat) : Machine :=
  {s with watches := s.watches.setIfInBounds l ((atD s.watches l).push i)}

private def attach (s : Machine) (i : Nat) : Machine :=
  let c := atD s.clauses i
  if c.size < 2 then s else watch (watch s (atD c 0) i) (atD c 1) i

private def start (n : Nat) (cs : Array RawClause) : Machine := Id.run do
  let mut s : Machine := {
    clauses := cs, watches := Array.replicate (2*n+2) #[],
    value := Array.replicate (n+1) 0, level := Array.replicate (n+1) 0,
    why := Array.replicate (n+1) 0}
  for i in [:cs.size] do
    let c := atD cs i
    if c.size == 1 then s := assign s (atD c 0) (i+1)
    s := attach s i
  return s

private def propagate (input : Machine) : Machine × Option Nat := Id.run do
  let mut s := input
  for _ in [:input.value.size] do
    if s.head ≥ s.trail.size then break
    let bad := opp (atD s.trail s.head)
    s := {s with head := s.head+1}
    let toVisit := atD s.watches bad
    let mut kept : Array Nat := #[]
    for j in [:toVisit.size] do
      let k := atD toVisit j
      let mut c := atD s.clauses k
      if atD c 0 == bad then
        c := (c.setIfInBounds 0 (atD c 1)).setIfInBounds 1 bad
        s := {s with clauses := s.clauses.setIfInBounds k c}
      let a := atD c 0
      if valueAt s a == a then
        kept := kept.push k
        continue
      let mut shifted := false
      for q in [2:c.size] do
        let x := atD c q
        if valueAt s x != opp x then
          c := (c.setIfInBounds q bad).setIfInBounds 1 x
          s := watch {s with clauses := s.clauses.setIfInBounds k c} x k
          shifted := true
          break
      if shifted then continue
      kept := kept.push k
      if valueAt s a == opp a then
        let tail := toVisit.extract (j+1) toVisit.size
        return ({s with watches := s.watches.setIfInBounds bad (kept ++ tail)}, some k)
      s := assign s a (k+1)
    s := {s with watches := s.watches.setIfInBounds bad kept}
  return (s,none)

private def back (s : Machine) (toLevel : Nat) : Machine := Id.run do
  if s.bounds.size ≤ toLevel then return s
  let cut := atD s.bounds toLevel
  let mut val := s.value
  let mut levels := s.level
  let mut reasons := s.why
  for j in [cut:s.trail.size] do
    let v := varId (atD s.trail j)
    val := val.setIfInBounds v 0
    levels := levels.setIfInBounds v 0
    reasons := reasons.setIfInBounds v 0
  return {s with
    value := val, level := levels, why := reasons,
    trail := s.trail.extract 0 cut, bounds := s.bounds.extract 0 toLevel, head := cut}

private def rawCode (c : RawClause) : Nat :=
  c.foldl (fun acc l => acc ||| ((1 : Nat) <<< l)) 0

private def maskClause (c : RawClause) : Clause :=
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (varId l)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩

private def explain (s : Machine) (k : Nat) (target : RawClause) : Step := Id.run do
  let wanted := rawCode target
  let mut live := rawCode (atD s.clauses k)
  let mut parents : Array Nat := #[]
  for j in [:s.trail.size] do
    let l := atD s.trail (s.trail.size-1-j)
    let bad := opp l
    if !(wanted.testBit bad) && live.testBit bad then
      let id := atD s.why (varId l) - 1
      let reason := rawCode (atD s.clauses id)
      parents := parents.push id
      live := (live ^^^ ((1 : Nat) <<< bad)) ||| (reason ^^^ ((1 : Nat) <<< l))
  return ⟨k,parents.toList,maskClause target⟩

private def analyze (s : Machine) (conflict : Nat) : RawClause × Nat := Id.run do
  let mut seen := 0
  let mut nTop := 0
  let mut cursor := s.trail.size
  let mut k := conflict
  let mut u := 0
  let mut ls := #[0]
  for _ in [:s.trail.size+1] do
    for l in atD s.clauses k do
      let v := varId l
      let level := atD s.level v
      if v != varId u && !(seen.testBit v) && level != 0 then
        seen := seen ||| ((1 : Nat) <<< v)
        if level == s.bounds.size then nTop := nTop+1 else ls := ls.push l
    for _ in [:cursor] do
      cursor := cursor-1
      u := atD s.trail cursor
      if seen.testBit (varId u) then break
    seen := seen ^^^ ((1 : Nat) <<< (varId u))
    nTop := nTop-1
    if nTop == 0 then break
    k := atD s.why (varId u) - 1
  ls := ls.setIfInBounds 0 (opp u)
  let mut jump := 0
  let mut pivot := 1
  for i in [1:ls.size] do
    let level := atD s.level (varId (atD ls i))
    if jump < level then
      jump := level
      pivot := i
  if 1 < pivot then
    let old := atD ls 1
    ls := (ls.setIfInBounds 1 (atD ls pivot)).setIfInBounds pivot old
  return (ls,jump)

private def run (initial : Machine) (choices : List Nat) : List Step := Id.run do
  let mut s := initial
  let mut rest := choices
  for _ in [:choices.length+4096] do
    let (next,conflict) := propagate s
    s := next
    match conflict with
    | some k =>
      if s.bounds.isEmpty then return (s.steps.push (explain s k #[])).toList
      let (learned,jump) := analyze s k
      let step := explain s k learned
      s := back s jump
      let id := s.clauses.size
      s := {s with
        clauses := s.clauses.push learned, steps := s.steps.push step,
        sinceRestart := s.sinceRestart + 1}
      s := assign (attach s id) (atD learned 0) (id+1)
      if s.restartAt ≤ s.sinceRestart then
        s := back s 0
        let r := s.restarts+1
        let low := ((r ^^^ (r-1))/2)+1
        s := {s with restarts := r, sinceRestart := 0, restartAt := 64+32*low}
    | none =>
      match rest with
      | [] => return s.steps.toList
      | l :: tail =>
        if l < 2 || 3851 < l || valueAt s l != 0 then return s.steps.toList
        rest := tail
        s := assign {s with bounds := s.bounds.push s.trail.size} l 0
  return s.steps.toList

private def withUnits (s : Machine) (units : List Nat) : Machine := Id.run do
  let mut state := s
  for l in units do
    let i := state.clauses.size
    state := assign {state with clauses := state.clauses.push #[l]} l (i+1)
  return state

def reconstructed (raw : Array (Array Nat)) (units choices : List Nat) : List Step :=
  run (withUnits (start 1925 raw) units) choices

def caseDB (base : Array Clause) (units : List Nat) : Array Clause :=
  base ++ (units.map fun l => maskClause #[l]).toArray

def caseResult (base : Array Clause) (raw : Array (Array Nat))
    (units choices : List Nat) : Clause :=
  let db := caseDB base units
  let steps := reconstructed raw units choices
  readClause (replay db steps) (db.size + steps.length - 1)

theorem case_unsat {v : Nat → Bool} (base : Array Clause) (raw : Array (Array Nat))
    (units choices : List Nat) (last : caseResult base raw units choices = empty) :
    ¬ Valid v (caseDB base units) := by
  exact refute (caseDB base units) (reconstructed raw units choices)
    ((caseDB base units).size + (reconstructed raw units choices).length - 1) last

def code (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

private theorem single_hold {v : Nat → Bool} (i : Nat) (b : Bool) (hb : v i = b) :
    (maskClause #[code i b]).Holds v := by
  cases b with
  | false =>
    refine ⟨i, Or.inr ⟨?_, hb⟩⟩
    have hdiv : (i * 2 + 1) / 2 = i := by omega
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm, hdiv]
  | true =>
    refine ⟨i, Or.inl ⟨?_, hb⟩⟩
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm]

theorem valid_more {v : Nat → Bool} (db : Array Clause) (hdb : Valid v db)
    (ls : List (Nat × Bool)) (hl : ∀ p ∈ ls, v p.1 = p.2) :
    Valid v (caseDB db (ls.map (fun p => code p.1 p.2))) := by
  intro c hc
  simp only [caseDB, Array.mem_append, List.mem_toArray, List.mem_map] at hc
  rcases hc with hold | ⟨l, ⟨p,hp,rfl⟩,rfl⟩
  · exact hdb c hold
  · exact single_hold p.1 p.2 (hl p hp)

end OMA.E107TraceSolver

namespace E107VerifiedSelection

private def chooseFrom (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    if keep i then x :: chooseFrom keep (i+1) xs else chooseFrom keep (i+1) xs

private theorem chooseFrom_mem (keep : Nat → Bool) {x : α} (xs : List α) :
    ∀ i, x ∈ chooseFrom keep i xs → x ∈ xs := by
  induction xs with
  | nil => simp [chooseFrom]
  | cons y ys ih =>
    intro i h
    unfold chooseFrom at h
    split at h
    · rcases List.mem_cons.mp h with e | rest
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih _ rest)
    · exact List.mem_cons_of_mem _ (ih _ h)

/-- Retain exactly the clauses whose original zero-based indices the mask selects. -/
def select (mask : Nat) (rows : Array α) : Array α :=
  (chooseFrom mask.testBit 0 rows.toList).toArray

theorem all_selected {P : α → Prop} {rows : Array α}
    (all : ∀ x ∈ rows, P x) (mask : Nat) : ∀ x ∈ select mask rows, P x := by
  intro x hx
  apply all x
  have mem : x ∈ chooseFrom mask.testBit 0 rows.toList := by
    simpa only [select,List.mem_toArray] using hx
  have orig := chooseFrom_mem mask.testBit rows.toList 0 mem
  exact Array.mem_toList_iff.mp orig

end E107VerifiedSelection

namespace E107VerifiedSelection

theorem all_selected_append {P : α → Prop} {rows extras : Array α}
    (all : ∀ x ∈ rows ++ extras, P x) (mask : Nat) :
    ∀ x ∈ select mask rows ++ extras, P x := by
  intro x hx
  rcases Array.mem_append.mp hx with left | right
  · apply all_selected (fun a ha => all a (Array.mem_append.mpr (Or.inl ha))) mask x left
  · exact all x (Array.mem_append.mpr (Or.inr right))

end E107VerifiedSelection

#print axioms Fleet107.refute
#print axioms OMA.E107TraceSolver.case_unsat
#print axioms OMA.E107TraceSolver.valid_more
#print axioms E107VerifiedSelection.all_selected_append
