/- SPDX-License-Identifier: Apache-2.0 -/

/-!
A finite stage has one branch at each index j < n and a private bridge (i,j)
for each i < j < n. The limit uses the same labels. Compatibility records
agreement on previously placed vertices, including every old bridge.
-/
namespace W19SubdivisionChain

universe u
variable {V : Type u}

/-- Row j contains the branch j and one bridge for each smaller index. -/
abbrev Vertex := (j : Nat) × Option (Fin j)
abbrev StageVertex (n : Nat) := (j : Fin n) × Option (Fin j.val)

def branch (j : Nat) : Vertex := ⟨j, none⟩
def bridge (i j : Nat) (h : i < j) : Vertex := ⟨j, some ⟨i, h⟩⟩

/-- A bridge joins precisely its two branch endpoints. -/
def Incidence (p q : Vertex) : Prop :=
  match p.2, q.2 with
  | none, some i => p.1 = i.val ∨ p.1 = q.1
  | some i, none => q.1 = i.val ∨ q.1 = p.1
  | _, _ => False

def label {n : Nat} (p : StageVertex n) : Vertex := ⟨p.1.val, p.2⟩
def includeOld {n : Nat} (p : StageVertex n) : StageVertex (n+1) :=
  ⟨p.1.castSucc, p.2⟩
def inStage (p : Vertex) (n : Nat) (h : p.1 < n) : StageVertex n :=
  ⟨⟨p.1, h⟩, p.2⟩

/-- Both the positive and negative edge information belong to a finite stage. -/
structure Good (Adj : V → V → Prop) (P : Vertex → V → Prop)
    {n : Nat} (f : StageVertex n → V) : Prop where
  injective : Function.Injective f
  adjacency : ∀ p q, Adj (f p) (f q) ↔ Incidence (label p) (label q)
  vertex : ∀ p, P (label p) (f p)

structure Induced (Adj : V → V → Prop) (P : Vertex → V → Prop)
    (f : Vertex → V) : Prop where
  injective : Function.Injective f
  adjacency : ∀ p q, Adj (f p) (f q) ↔ Incidence p q
  vertex : ∀ p, P p (f p)

/-- A new row has a new branch (none) and n new bridges (some i). -/
def newRow {n : Nat} (p : Option (Fin n)) : StageVertex (n+1) := ⟨Fin.last n, p⟩

def appendRow {n : Nat} (f : StageVertex n → V) (row : Option (Fin n) → V) :
    StageVertex (n+1) → V := fun ⟨j, t⟩ =>
  Fin.lastCases (motive := fun k => Option (Fin k.val) → V) row
    (fun i v => f ⟨i, v⟩) j t

theorem append_old {n : Nat} (f : StageVertex n → V) (row : Option (Fin n) → V)
    (p : StageVertex n) : appendRow f row (includeOld p) = f p := by
  cases p
  simp [appendRow, includeOld]

theorem append_new {n : Nat} (f : StageVertex n → V) (row : Option (Fin n) → V)
    (p : Option (Fin n)) : appendRow f row (newRow p) = row p := by
  simp [appendRow, newRow]

private theorem split_row {n : Nat} (p : StageVertex (n+1)) :
    (∃ v, p = includeOld v) ∨ (∃ t, p = newRow t) := by
  obtain ⟨j, p⟩ := p
  induction j using Fin.lastCases with
  | last => exact Or.inr ⟨p, rfl⟩
  | cast i => exact Or.inl ⟨⟨i, p⟩, rfl⟩

private theorem incidence_symm (p q : Vertex) : Incidence p q ↔ Incidence q p := by
  obtain ⟨i, u⟩ := p
  obtain ⟨j, v⟩ := q
  cases u <;> cases v <;> exact Iff.rfl

/-- To extend a good stage it suffices to check the candidate new row, its
interaction with the old stage, and the vertex predicates on that row. -/
theorem good_append_row
    (Adj : V → V → Prop) (symm : ∀ a b, Adj a b → Adj b a)
    (P : Vertex → V → Prop) {n : Nat}
    (f : StageVertex n → V) (good : Good Adj P f)
    (row : Option (Fin n) → V) (inj : Function.Injective row)
    (fresh : ∀ p t, f p ≠ row t)
    (cross : ∀ p t, Adj (f p) (row t) ↔ Incidence (label p) (label (newRow t)))
    (within : ∀ s t, Adj (row s) (row t) ↔ Incidence (label (newRow s)) (label (newRow t)))
    (vertex : ∀ t, P (label (newRow t)) (row t)) :
    Good Adj P (appendRow f row) := by
  constructor
  · intro p q
    rcases split_row p with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases split_row q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      simp only [append_old, append_new] <;> intro h
    · exact congrArg includeOld (good.injective h)
    · exact (fresh p q h).elim
    · exact (fresh q p h.symm).elim
    · exact congrArg newRow (inj h)
  · intro p q
    rcases split_row p with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases split_row q with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      simp only [append_old, append_new]
    · exact good.adjacency p q
    · exact cross p q
    · exact (Iff.intro (symm _ _) (symm _ _)).trans ((cross q p).trans (incidence_symm _ _))
    · exact within p q
  · intro p
    rcases split_row p with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · rw [append_old]
      exact good.vertex p
    · rw [append_new]
      exact vertex t

/-- The unique map agreeing with the chain is an induced embedding and respects
all vertex predicates. The graph relation may be supplied as G.Adj. -/
theorem coherent_limit
    (Adj : V → V → Prop) (P : Vertex → V → Prop)
    (stage : (n : Nat) → StageVertex n → V)
    (good : ∀ n, Good Adj P (stage n))
    (step : ∀ n p, stage (n+1) (includeOld p) = stage n p) :
    ∃ f : Vertex → V, Induced Adj P f ∧
      (∀ n p, f (label p) = stage n p) ∧
      ∀ g : Vertex → V, (∀ n p, g (label p) = stage n p) → g = f := by
  let f (p : Vertex) := stage (p.1+1) (inStage p _ (Nat.lt_succ_self _))
  have stable (p : Vertex) (n : Nat) (h : p.1+1 ≤ n) :
      stage n (inStage p n h) = f p := by
    induction h with
    | refl => rfl
    | @step n hn ih => exact (step n (inStage p n hn)).trans ih
  have agree (n : Nat) (p : StageVertex n) : f (label p) = stage n p :=
    (stable (label p) n p.1.isLt).symm
  refine ⟨f, ⟨?_, ?_, ?_⟩, agree, ?_⟩
  · intro p q heq
    let n := max p.1 q.1 + 1
    have hp : p.1 < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hq : q.1 < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have eq := (stable p n hp).trans (heq.trans (stable q n hq).symm)
    exact congrArg label ((good n).injective eq)
  · intro p q
    let n := max p.1 q.1 + 1
    have hp : p.1 < n := Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have hq : q.1 < n := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    rw [← stable p n hp, ← stable q n hq]
    exact (good n).adjacency _ _
  · intro p
    exact (good (p.1+1)).vertex (inStage p _ (Nat.lt_succ_self _))
  · intro g hg
    funext p
    exact hg (p.1+1) (inStage p _ (Nat.lt_succ_self _))

/-- Viability may carry additional conditions on reservoirs or codegrees.
Only viable embeddings require a successor, and the successor must retain
viability as well as agree on both sorts of old vertices. -/
theorem induced_of_viable_extensions
    (Adj : V → V → Prop) (P : Vertex → V → Prop)
    (Viable : (n : Nat) → (StageVertex n → V) → Prop)
    (sound : ∀ n f, Viable n f → Good Adj P f)
    (base : ∃ f, Viable 0 f)
    (extend : ∀ n f, Viable n f → ∃ g, Viable (n+1) g ∧
      ∀ p, g (includeOld p) = f p) :
    ∃ f : Vertex → V, Induced Adj P f := by
  let State (n : Nat) := {f : StageVertex n → V // Viable n f}
  let first : State 0 := ⟨Classical.choose base, Classical.choose_spec base⟩
  let next (n : Nat) (s : State n) : State (n+1) :=
    ⟨Classical.choose (extend n s.val s.property),
      (Classical.choose_spec (extend n s.val s.property)).1⟩
  let states : (n : Nat) → State n := Nat.rec first next
  have step (n : Nat) (p : StageVertex n) :
      (states (n+1)).val (includeOld p) = (states n).val p :=
    (Classical.choose_spec (extend n (states n).val (states n).property)).2 p
  obtain ⟨f, hf, _, _⟩ := coherent_limit Adj P (fun n => (states n).val)
    (fun n => sound n _ (states n).property) step
  exact ⟨f, hf⟩

#print axioms good_append_row
#print axioms coherent_limit
#print axioms induced_of_viable_extensions

end W19SubdivisionChain
