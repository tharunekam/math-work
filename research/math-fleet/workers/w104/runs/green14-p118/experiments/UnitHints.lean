import Init

namespace Green14Unit

structure Literal where
  point : Nat
  color : Bool
deriving DecidableEq

def Literal.flip (l : Literal) : Literal := ⟨l.point, !l.color⟩
abbrev Clause := List Literal

def Holds (board : Nat → Bool) (l : Literal) : Prop := board l.point = l.color
def TrueClause (board : Nat → Bool) (cl : Clause) : Prop := ∃ l ∈ cl, Holds board l
def Agrees (board : Nat → Bool) (pins : List Literal) : Prop := ∀ l ∈ pins, Holds board l

def live (pins : List Literal) (cl : Clause) : Clause :=
  cl.filter (fun l => decide (l.flip ∉ pins))

theorem incompatible {board : Nat → Bool} {l : Literal}
    (h : Holds board l) (k : Holds board l.flip) : False := by
  rcases l with ⟨p, b⟩
  cases b <;> simp [Holds, Literal.flip] at h k <;> simp_all

theorem live_true {board : Nat → Bool} {pins : List Literal} {cl : Clause}
    (good : Agrees board pins) (yes : TrueClause board cl) : TrueClause board (live pins cl) := by
  obtain ⟨l, member, right⟩ := yes
  refine ⟨l, List.mem_filter.mpr ⟨member, ?_⟩, right⟩
  apply decide_eq_true
  intro counter
  exact incompatible right (good _ counter)

inductive Hints where
  | conflict (cl : Clause)
  | unit (cl : Clause) (l : Literal) (rest : Hints)

def Hints.Supported (board : Nat → Bool) : Hints → Prop
  | .conflict cl => TrueClause board cl
  | .unit cl _ rest => TrueClause board cl ∧ rest.Supported board

def Hints.check : Hints → List Literal → Bool
  | .conflict cl, pins => decide (live pins cl = [])
  | .unit cl l rest, pins => decide (live pins cl = [l]) && rest.check (l :: pins)

theorem Hints.reject {board : Nat → Bool} (s : Hints) (pins : List Literal)
    (supported : s.Supported board) (good : Agrees board pins)
    (accepted : s.check pins = true) : False := by
  induction s generalizing pins with
  | conflict cl =>
    obtain ⟨w, member, _⟩ := live_true good supported
    have empty : live pins cl = [] := of_decide_eq_true accepted
    simp [empty] at member
  | unit cl l rest ih =>
    obtain ⟨proves, more⟩ := supported
    change (decide (live pins cl = [l]) && rest.check (l :: pins)) = true at accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨one, acceptedRest⟩ := accepted
    have singleton : live pins cl = [l] := of_decide_eq_true one
    obtain ⟨w, member, truth⟩ := live_true good proves
    have same : w = l := by simpa [singleton] using member
    apply ih (l :: pins) more _ acceptedRest
    intro q hq
    rcases List.mem_cons.mp hq with e | e
    · simpa [e, same] using truth
    · exact good q e

theorem agrees_counterexample {board : Nat → Bool} {cl : Clause}
    (none : ¬ TrueClause board cl) : Agrees board (cl.map Literal.flip) := by
  intro q member
  obtain ⟨l, hl, eq⟩ := List.mem_map.mp member
  subst q
  have fails : ¬ Holds board l := fun h => none ⟨l, hl, h⟩
  rcases l with ⟨p,b⟩
  cases b <;> cases a : board p <;> simp_all [Holds,Literal.flip]

theorem learned {board : Nat → Bool} (cl : Clause) (s : Hints)
    (supported : s.Supported board) (accepted : s.check (cl.map Literal.flip) = true) :
    TrueClause board cl := by
  apply Classical.byContradiction
  intro h
  exact s.reject _ supported (agrees_counterexample h) accepted

#print axioms Hints.reject
#print axioms learned

end Green14Unit
