module
prelude
public import W868Draft.FiveWordSemantics

@[expose] public section

namespace W868.FiveWord

/-- A finite successor list is an overapproximation of all legal nonzero
coordinate continuations. It certifies a nonempty residual target. -/
def frontierPass (s : State) (next : List State) : Bool :=
  decide (s ≠ nilRows) && columns.all fun q =>
    if q = zeroCol then true else
      match advance q s with
      | none => true
      | some t => next.any (fun u => decide (t = u))

def Unreachable (s : State) : Prop := ∀ qs : List Column, words qs ≠ s

private theorem member_columns (q : Column) : q ∈ columns := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> simp [columns]

private theorem pop_prepend' (x : Trit) (s : List Trit) :
    pop x (prepend x s) = some s := by cases x <;> rfl

private theorem advance_push' (q : Column) (s : State) : advance q (push q s) = some s := by
  cases s
  simp only [advance,push,pop_prepend']
  rfl

theorem unreachable_of_frontier {s : State} (next : List State)
    (pass : frontierPass s next = true) (tail : ∀ t ∈ next, Unreachable t) :
    Unreachable s := by
  have pieces := Bool.and_eq_true_iff.mp pass
  intro qs
  induction qs with
  | nil =>
    intro hit
    exact (of_decide_eq_true pieces.1) hit.symm
  | cons q qs ih =>
    intro hit
    by_cases hz : q = zeroCol
    · subst q
      apply ih
      simpa [words,push,zeroCol,Trit.sub,Trit.neg,prepend] using hit
    · have step : advance q s = some (words qs) := by
        rw [← hit]
        exact advance_push' q (words qs)
      have valid := List.all_eq_true.mp pieces.2 q (member_columns q)
      have found : next.any (fun u => decide (words qs = u)) = true := by
        simpa [hz,step] using valid
      obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp found
      exact tail t ht qs (of_decide_eq_true eq)

theorem empty_unreachable (t : State) (h : t ∈ ([] : List State)) : Unreachable t :=
  (List.not_mem_nil h).elim

theorem cons_unreachable {head : State} {rest : List State}
    (h : Unreachable head) (r : ∀ t ∈ rest, Unreachable t) :
    ∀ t ∈ head :: rest, Unreachable t := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | mem
  · exact eq ▸ h
  · exact r t mem

end W868.FiveWord

#print axioms W868.FiveWord.unreachable_of_frontier
