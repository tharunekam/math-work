import Init

/-! Local coding of consecutive Rule 30 column streams with two further right columns. -/
namespace Rule30TraceCode

inductive Letter
  | x | y | b
  deriving DecidableEq

open Letter

def update (left center right : Bool) := xor left (center || right)
def symbol (b c : Bool) : Letter := if b then .b else if c then .y else .x
def center : Letter → Bool
  | .b => true
  | _ => false
def leftBit : Letter → Bool → Bool
  | .x, next => next
  | _, next => !next
def rightBit : Letter → Letter → Bool
  | _, .y => true
  | .y, .b => true
  | _, _ => false

theorem decode (a b c : Bool) :
    (leftBit (symbol b c) (update a b c),center (symbol b c))=(a,b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem forbid_yx (b c d b' : Bool) :
    ¬ (symbol b c=.y ∧ symbol b' (update b c d)=.x) := by
  cases b <;> cases c <;> cases d <;> cases b' <;> decide

theorem forbid_yby (b c d b' d' b'' : Bool) :
    ¬ (symbol b c=.y ∧ symbol b' (update b c d)=.b ∧
       symbol b'' (update b' (update b c d) d')=.y) := by
  cases b <;> cases c <;> cases d <;> cases b' <;> cases d' <;> cases b'' <;> decide

/-- At an allowed three-letter window, assign the next two right columns and
recover both central updates. Each chosen value of the first right column
agrees across overlapping windows. -/
theorem realize (p q r : Letter)
    (xy : ¬(q=.y ∧ r=.x)) (yby : ¬(p=.y ∧ q=.b ∧ r=.y)) :
    let b := center q
    let b' := center r
    let a := leftBit q b'
    let c := rightBit p q
    let c' := rightBit q r
    let d := xor b c'
    symbol b c=q ∧ update a b c=b' ∧ update b c d=c' := by
  cases p <;> cases q <;> cases r <;> first | decide | simp_all

/-- A genuine orbit supplies a ternary stream with both forbidden-word
conditions and exact two-site reconstruction from the stream and next bit. -/
theorem physical (x : Nat → Int → Bool)
    (u : ∀t i, x (t+1) i=update (x t (i-1)) (x t i) (x t (i+1)))
    (i : Int) :
    let code := fun t => symbol (x t i) (x t (i+1))
    (∀t, (leftBit (code t) (x (t+1) i),center (code t))=(x t (i-1),x t i)) ∧
    (∀t, ¬(code t=.y ∧ code (t+1)=.x)) ∧
    (∀t, ¬(code t=.y ∧ code (t+1)=.b ∧ code (t+2)=.y)) := by
  dsimp only
  constructor
  · intro t
    rw [u]
    exact decode _ _ _
  constructor
  · intro t
    rw [u t (i+1),show i+1-1=i by omega]
    exact forbid_yx _ _ _ _
  · intro t
    rw [u (t+1) (i+1),u t (i+1),show i+1-1=i by omega]
    exact forbid_yby _ _ _ _ _ _

/-- Every bi-infinite allowed word has a realization on four consecutive
sites, with the two internal sites satisfying Rule 30. -/
theorem strip_of_word (w : Int → Letter)
    (yx : ∀t, ¬(w t=.y ∧ w (t+1)=.x))
    (yby : ∀t, ¬(w t=.y ∧ w (t+1)=.b ∧ w (t+2)=.y)) :
    ∃ a b c d : Int → Bool, ∀t,
      symbol (b t) (c t)=w t ∧ update (a t) (b t) (c t)=b (t+1) ∧
      update (b t) (c t) (d t)=c (t+1) := by
  let b := fun t => center (w t)
  let a := fun t => leftBit (w t) (b (t+1))
  let c := fun t => rightBit (w (t-1)) (w t)
  let d := fun t => xor (b t) (c (t+1))
  refine ⟨a,b,c,d,?_⟩
  intro t
  have three := yby (t-1)
  rw [show t-1+1=t by omega,show t-1+2=t+1 by omega] at three
  have h := realize (w (t-1)) (w t) (w (t+1)) (yx t) three
  simpa only [a,b,c,d,show t+1-1=t by omega] using h

end Rule30TraceCode
#print axioms Rule30TraceCode.decode
#print axioms Rule30TraceCode.forbid_yx
#print axioms Rule30TraceCode.forbid_yby
#print axioms Rule30TraceCode.realize
#print axioms Rule30TraceCode.physical
#print axioms Rule30TraceCode.strip_of_word
