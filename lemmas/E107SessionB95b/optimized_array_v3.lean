import Init

/-!
Persistent arrays for proof-producing computation. The trusted use of this
structure requires only that every stored value has a property; no read/write
equation or array-bound invariant is trusted by the resolution checker.

Session sess-20261210-0027-b95b. Existing E107 source and certificate authorship
remain with W9061580, W9061629, 2b25, bdd2, b23a, and the cited collaborators.
-/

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
