module
prelude
public import Init

@[expose] public section

namespace W868.FiveWord

inductive Trit where
  | zero | plus | minus
deriving DecidableEq, BEq

def Trit.neg : Trit → Trit
  | .zero => .zero
  | .plus => .minus
  | .minus => .plus

/-- Subtraction in F₃ on the representatives 0,1,-1. -/
def Trit.sub : Trit → Trit → Trit
  | .zero, b => b.neg
  | a, .zero => a
  | .plus, .plus | .minus, .minus => .zero
  | .plus, .minus => .minus
  | .minus, .plus => .plus

structure Column where
  a : Trit
  b : Trit
  c : Trit
deriving DecidableEq, BEq

structure Six (T : Type) where
  a : T
  b : T
  c : T
  ab : T
  ac : T
  bc : T
deriving DecidableEq, BEq

abbrev State := Six (List Trit)

def nilRows : State := ⟨[],[],[],[],[],[]⟩

def prepend : Trit → List Trit → List Trit
  | .zero, s => s
  | x, s => x :: s

def pop : Trit → List Trit → Option (List Trit)
  | .zero, s => some s
  | _, [] => none
  | x, y::s => if x == y then some s else none

def push (q : Column) (s : State) : State :=
  ⟨prepend q.a s.a, prepend q.b s.b, prepend q.c s.c,
    prepend (q.a.sub q.b) s.ab, prepend (q.a.sub q.c) s.ac, prepend (q.b.sub q.c) s.bc⟩

/-- The six signed nonzero-coordinate words of x,y,z,x-y,x-z,y-z, in order. -/
def words : List Column → State
  | [] => nilRows
  | q::qs => push q (words qs)

def advance (q : Column) (s : State) : Option State := do
  let a ← pop q.a s.a
  let b ← pop q.b s.b
  let c ← pop q.c s.c
  let ab ← pop (q.a.sub q.b) s.ab
  let ac ← pop (q.a.sub q.c) s.ac
  let bc ← pop (q.b.sub q.c) s.bc
  return ⟨a,b,c,ab,ac,bc⟩

private theorem pop_prepend (x : Trit) (s : List Trit) :
    pop x (prepend x s) = some s := by cases x <;> rfl

private theorem advance_push (q : Column) (s : State) : advance q (push q s) = some s := by
  cases s
  simp only [advance,push,pop_prepend]
  rfl

def zeroCol : Column := ⟨.zero,.zero,.zero⟩

def columns : List Column :=
  [⟨.zero,.zero,.zero⟩,⟨.zero,.zero,.plus⟩,⟨.zero,.zero,.minus⟩,⟨.zero,.plus,.zero⟩,⟨.zero,.plus,.plus⟩,⟨.zero,.plus,.minus⟩,⟨.zero,.minus,.zero⟩,⟨.zero,.minus,.plus⟩,⟨.zero,.minus,.minus⟩,⟨.plus,.zero,.zero⟩,⟨.plus,.zero,.plus⟩,⟨.plus,.zero,.minus⟩,⟨.plus,.plus,.zero⟩,⟨.plus,.plus,.plus⟩,⟨.plus,.plus,.minus⟩,⟨.plus,.minus,.zero⟩,⟨.plus,.minus,.plus⟩,⟨.plus,.minus,.minus⟩,⟨.minus,.zero,.zero⟩,⟨.minus,.zero,.plus⟩,⟨.minus,.zero,.minus⟩,⟨.minus,.plus,.zero⟩,⟨.minus,.plus,.plus⟩,⟨.minus,.plus,.minus⟩,⟨.minus,.minus,.zero⟩,⟨.minus,.minus,.plus⟩,⟨.minus,.minus,.minus⟩]

private theorem mem_columns (q : Column) : q ∈ columns := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> simp [columns]

/-- A positive blocked result certifies exhaustion independent of the number
of remaining columns. Running out of depth without proving this returns false. -/
def blocked : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s => (s != nilRows) && columns.all fun q =>
      if q = zeroCol then true else
        match advance q s with
        | none => true
        | some t => blocked fuel t

private inductive Realizes : State → Prop
  | done : Realizes nilRows
  | step {s t} (q : Column) (nz : q ≠ zeroCol) (ok : advance q s = some t)
      (tail : Realizes t) : Realizes s

private theorem words_realize (qs : List Column) : Realizes (words qs) := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    by_cases hz : q = zeroCol
    · subst q
      simpa [words, push, zeroCol, Trit.sub, Trit.neg, prepend] using ih
    · exact .step q hz (advance_push q (words qs)) ih

private theorem sound {fuel : Nat} {s : State} (pass : blocked fuel s = true) :
    ¬ Realizes s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    intro real
    have pieces := (Bool.and_eq_true_iff).mp pass
    cases real with
    | done => exact Bool.noConfusion pieces.1
    | step q nz ok tail =>
      have h := List.all_eq_true.mp pieces.2 q (mem_columns q)
      apply ih _ tail
      simpa [nz,ok] using h

def pattern : Bool → List Trit
  | true => [.plus,.plus,.minus,.plus,.plus]
  | false => [.minus,.minus,.plus,.minus,.minus]

def signed (a b c ab ac bc : Bool) : State :=
  ⟨pattern a, pattern b, pattern c, pattern ab, pattern ac, pattern bc⟩

/-- Exhausting the finite frontier rules out every list of coordinate triples. -/
theorem no_of_blocked {fuel : Nat} {s : State} (pass : blocked fuel s = true) (qs : List Column) :
    words qs ≠ s := by
  intro eq
  exact sound pass (eq ▸ words_realize qs)

end W868.FiveWord

#print axioms W868.FiveWord.no_of_blocked
