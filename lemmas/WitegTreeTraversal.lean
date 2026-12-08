module
prelude
public import Init.Data.List.Lemmas
public import Init.Omega
public import Init.WFTactics
public import Init.Data.Repr
public import Init.Data.BEq

@[expose] public section

/-! Bounded traversal of the finite abundance trees. A cutoff, exhausted
depth, or failed resource allocation contributes an unresolved state.
Only the two abundance comparisons can certify a leaf as closed. -/
namespace WitegTreeTraversal

inductive Decision (S : Type) where
  | lower
  | upper
  | cutoff
  | children (next : List (Option S))

structure Count where
  visited : Nat := 0
  lower : Nat := 0
  upper : Nat := 0
  unresolved : Nat := 0
  deriving BEq, DecidableEq, Repr

instance : Add Count where
  add a b := ⟨a.visited + b.visited, a.lower + b.lower,
    a.upper + b.upper, a.unresolved + b.unresolved⟩

def childrenCount {S : Type} (f : S → Count) : List (Option S) → Count
  | [] => {}
  | none :: rest => { unresolved := 1 : Count } + childrenCount f rest
  | some s :: rest => f s + childrenCount f rest

def visit {S : Type} (dispatch : S → Decision S) : Nat → S → Count
  | 0, _ => { visited := 1, unresolved := 1 }
  | depth+1, s =>
    match dispatch s with
    | .lower => { visited := 1, lower := 1 }
    | .upper => { visited := 1, upper := 1 }
    | .cutoff => { visited := 1, unresolved := 1 }
    | .children cs => { visited := 1 : Count } + childrenCount (visit dispatch depth) cs

private theorem child_closed {S : Type} (f : S → Count) {cs : List (Option S)}
    (ok : (childrenCount f cs).unresolved = 0) :
    none ∉ cs ∧ ∀ s, some s ∈ cs → (f s).unresolved = 0 := by
  induction cs with
  | nil => simp
  | cons child rest ih =>
    cases child with
    | none =>
      change 1 + (childrenCount f rest).unresolved = 0 at ok
      omega
    | some c =>
      change (f c).unresolved + (childrenCount f rest).unresolved = 0 at ok
      have htail := ih (by omega)
      refine ⟨by simpa using htail.1, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with e | m
      · cases e
        omega
      · exact htail.2 s m

/-- A zero unresolved count excludes every genuine realization as soon as
the two leaf comparisons are impossible for genuine states and an expanded
genuine state has a genuine child or a recorded failed allocation. -/
theorem excludes {S : Type} (dispatch : S → Decision S) (genuine : S → Prop)
    (preserves : ∀ s, genuine s → match dispatch s with
      | .lower | .upper => False
      | .cutoff => True
      | .children cs => none ∈ cs ∨ ∃ child, some child ∈ cs ∧ genuine child)
    (depth : Nat) (s : S) (closed : (visit dispatch depth s).unresolved = 0) :
    ¬ genuine s := by
  intro real
  induction depth generalizing s with
  | zero => simp [visit] at closed
  | succ d ih =>
    have witness := preserves s real
    cases h : dispatch s with
    | lower => simp only [h] at witness
    | upper => simp only [h] at witness
    | cutoff => simp [visit, h] at closed
    | children cs =>
      rw [visit, h] at closed
      change 0 + (childrenCount (visit dispatch d) cs).unresolved = 0 at closed
      have checked := child_closed (visit dispatch d) (Nat.zero_add _ ▸ closed)
      rw [h] at witness
      rcases witness with fail | ⟨child, mem, genuineChild⟩
      · exact checked.1 fail
      · exact ih child (checked.2 child mem) genuineChild

end WitegTreeTraversal
