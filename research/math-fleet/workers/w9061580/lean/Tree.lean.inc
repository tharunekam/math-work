namespace Fleet107

inductive ClauseTree where
  | leaf (value : Clause)
  | fork (half : Nat) (left right : ClauseTree)

def treeRead : ClauseTree → Nat → Clause
  | .leaf c, _ => c
  | .fork half left right, i =>
    if i < half then treeRead left i else treeRead right (i - half)

def treeWrite : ClauseTree → Nat → Clause → ClauseTree
  | .leaf _, _, c => .leaf c
  | .fork half left right, i, c =>
    if i < half then .fork half (treeWrite left i c) right
    else .fork half left (treeWrite right (i - half) c)

def treeBuild : Nat → List Clause → ClauseTree × List Clause
  | 0, [] => (.leaf taut, [])
  | 0, c :: cs => (.leaf c, cs)
  | n + 1, cs =>
    let left := treeBuild n cs
    let right := treeBuild n left.2
    (.fork ((1 : Nat) <<< n) left.1 right.1, right.2)

def TreeValid (v : Nat → Bool) : ClauseTree → Prop
  | .leaf c => c.Holds v
  | .fork _ left right => TreeValid v left ∧ TreeValid v right

def ClausesHold (v : Nat → Bool) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, c.Holds v

theorem treeBuild_valid {v : Nat → Bool} (n : Nat) (cs : List Clause) (hc : ClausesHold v cs) :
    TreeValid v (treeBuild n cs).1 ∧ ClausesHold v (treeBuild n cs).2 := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => exact ⟨holds_taut v, hc⟩
    | cons c cs =>
      exact ⟨hc c (List.Mem.head _), fun x hx => hc x (List.Mem.tail _ (show x ∈ cs from hx))⟩
  | succ n ih =>
    have hl := ih cs hc
    have hr := ih (treeBuild n cs).2 hl.2
    exact ⟨⟨hl.1, hr.1⟩, hr.2⟩

theorem treeRead_holds {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t) (i : Nat) :
    (treeRead t i).Holds v := by
  induction t generalizing i with
  | leaf c => exact ht
  | fork half l r il ir =>
    by_cases h : i < half
    · simpa [treeRead, h] using il ht.1 i
    · simpa [treeRead, h] using ir ht.2 (i - half)

theorem treeWrite_valid {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (i : Nat) (c : Clause) (hc : c.Holds v) : TreeValid v (treeWrite t i c) := by
  induction t generalizing i with
  | leaf _ => exact hc
  | fork half l r il ir =>
    by_cases h : i < half
    · simpa [treeWrite, h, TreeValid] using And.intro (il ht.1 i) ht.2
    · simpa [treeWrite, h, TreeValid] using And.intro ht.1 (ir ht.2 (i - half))

def treeParents (t : ClauseTree) : Clause → List Nat → Clause
  | c, [] => c
  | c, i :: is => treeParents t (c.resolve (treeRead t i)) is

theorem treeParents_holds {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (ids : List Nat) (c : Clause) (hc : c.Holds v) : (treeParents t c ids).Holds v := by
  induction ids generalizing c with
  | nil => exact hc
  | cons i is ih => exact ih _ (Clause.holds_resolve hc (treeRead_holds t ht i))

def treeNext (t : ClauseTree) (out : Nat) (s : Step) : ClauseTree :=
  treeWrite t out ((treeParents t (treeRead t s.first) s.rest).both s.weaken)

theorem treeNext_valid {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (out : Nat) (s : Step) : TreeValid v (treeNext t out s) :=
  treeWrite_valid t ht out _ (Clause.holds_both_left _ (treeParents_holds t ht s.rest _
    (treeRead_holds t ht s.first)))

def treeBlock (dict : Array Nat) : List Nat → ClauseTree × Nat → ClauseTree × Nat
  | [], state => state
  | word :: words, state =>
    treeBlock dict words (treeNext state.1 state.2 (numStep dict word), state.2 + 1)

theorem treeBlock_valid {v : Nat → Bool} (dict : Array Nat) (words : List Nat)
    (state : ClauseTree × Nat) (ht : TreeValid v state.1) :
    TreeValid v (treeBlock dict words state).1 := by
  induction words generalizing state with
  | nil => exact ht
  | cons word words ih =>
    exact ih _ (treeNext_valid state.1 ht state.2 (numStep dict word))

def treeBlocks (dict : Array Nat) : List (List Nat) → ClauseTree × Nat → ClauseTree × Nat
  | [], state => state
  | block :: blocks, state => treeBlocks dict blocks (treeBlock dict block state)

theorem treeBlocks_valid {v : Nat → Bool} (dict : Array Nat) (blocks : List (List Nat))
    (state : ClauseTree × Nat) (ht : TreeValid v state.1) :
    TreeValid v (treeBlocks dict blocks state).1 := by
  induction blocks generalizing state with
  | nil => exact ht
  | cons block blocks ih => exact ih _ (treeBlock_valid dict block state ht)

def treeResult (dict : Array Nat) (blocks : List (List Nat)) (db : Array Clause) (id : Nat) :
    Clause :=
  let initial := (treeBuild 15 db.toList).1
  treeRead (treeBlocks dict blocks (initial, db.size)).1 id

theorem unsat_of_tree {v : Nat → Bool} (dict : Array Nat) (blocks : List (List Nat))
    (db : Array Clause) (id : Nat) (h : treeResult dict blocks db id = empty) : ¬ Valid v db := by
  intro hd
  have hcs : ClausesHold v db.toList := by
    intro c hc
    exact hd c (Array.mem_def.mpr hc)
  have hinit := (treeBuild_valid 15 db.toList hcs).1
  have hdone := treeBlocks_valid dict blocks ((treeBuild 15 db.toList).1, db.size) hinit
  have hold : (treeResult dict blocks db id).Holds v := treeRead_holds _ hdone id
  rw [h] at hold
  exact no_empty hold

end Fleet107
