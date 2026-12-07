module
prelude
public import W868Draft.FiveWordSemantics

@[expose] public section

namespace W868.FiveWord

/-- Relabel the four vertices of a candidate tetrahedron, or negate all coordinates. -/
inductive Move where
  | swapAB | swapBC | swapOriginA | negate
deriving DecidableEq

def Move.column (m : Move) (p : Column) : Column :=
  match m with
  | .swapAB => ⟨p.b,p.a,p.c⟩
  | .swapBC => ⟨p.a,p.c,p.b⟩
  | .swapOriginA => ⟨p.a.neg,p.b.sub p.a,p.c.sub p.a⟩
  | .negate => ⟨p.a.neg,p.b.neg,p.c.neg⟩

def Move.relabel {U : Type} (m : Move) (neg : U → U) (p : Six U) : Six U :=
  match m with
  | .swapAB => ⟨p.b,p.a,p.c,neg p.ab,p.bc,p.ac⟩
  | .swapBC => ⟨p.a,p.c,p.b,p.ac,p.ab,neg p.bc⟩
  | .swapOriginA => ⟨neg p.a,neg p.ab,neg p.ac,neg p.b,neg p.c,p.bc⟩
  | .negate => ⟨neg p.a,neg p.b,neg p.c,neg p.ab,neg p.ac,neg p.bc⟩

private theorem push_relabel (m : Move) (p : Column) (s : State) :
    push (m.column p) (m.relabel (List.map Trit.neg) s) =
      m.relabel (List.map Trit.neg) (push p s) := by
  obtain ⟨a,b,c⟩ := p
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

theorem words_relabel (m : Move) (qs : List Column) :
    words (qs.map m.column) = m.relabel (List.map Trit.neg) (words qs) := by
  induction qs with
  | nil => cases m <;> rfl
  | cons q qs ih => exact (congrArg (push (m.column q)) ih).trans (push_relabel m q (words qs))

def target (s : Six Bool) : State := signed s.a s.b s.c s.ab s.ac s.bc

def Excluded (s : Six Bool) : Prop := ∀ qs, words qs ≠ target s

private theorem neg_pattern (b : Bool) : (pattern b).map Trit.neg = pattern (!b) := by
  cases b <;> rfl

private theorem target_relabel (m : Move) (s : Six Bool) :
    m.relabel (List.map Trit.neg) (target s) = target (m.relabel Bool.not s) := by
  cases m <;> simp [Move.relabel,target,signed,neg_pattern]

theorem excluded_of_move (m : Move) (s : Six Bool) (h : Excluded (m.relabel Bool.not s)) :
    Excluded s := by
  intro qs eq
  apply h (qs.map m.column)
  rw [words_relabel, eq,target_relabel]

end W868.FiveWord

#print axioms W868.FiveWord.excluded_of_move
