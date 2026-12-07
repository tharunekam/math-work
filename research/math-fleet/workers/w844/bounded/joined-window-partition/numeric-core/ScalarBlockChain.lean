module
public import BlockConcatenate

@[expose] public section
namespace W844MiddleSlice4_1.ScalarBlockChain
open H2Seg H2Demo H2MiddleSweep SegmentSplit

structure Boundary where
  rough : Nat
  mask : Nat
  stopped : Bool
deriving DecidableEq

def advance (x y A S : Nat) : List Nat → Nat → Nat → Boundary
  | [], r, m => ⟨r,m,false⟩
  | p :: rest, r, m =>
    if Nat.ble ((x/p)/(2*A+1)) p then ⟨r,m,true⟩ else
      let phase := (A + (p+1)/2) % p
      advance x y A S rest (nextR r y p)
        (m &&& (cpat p (depthOf S p) (S+p) >>> phase))

def boundary (result : Result) : Boundary :=
  ⟨result.rough,result.mask,result.stopped⟩

theorem advance_eq (x y A S P N : Nat) (ps : List Nat) (r m : Nat) :
    boundary (block x y A S P N ps r m) = advance x y A S ps r m := by
  induction ps generalizing r m with
  | nil => rfl
  | cons p ps ih =>
    simp only [block, advance]
    split
    · rfl
    · exact ih _ _

def forward (x y A S : Nat) (st : Boundary) (ps : List Nat) : Boundary :=
  if st.stopped then st else advance x y A S ps st.rough st.mask

noncomputable def score (x y A S P N : Nat) (st : Boundary) (ps : List Nat) : Int :=
  if st.stopped then 0 else (block x y A S P N ps st.rough st.mask).total

noncomputable def remaining (x y A S P N : Nat) (st : Boundary) (ps : List Nat) : Int :=
  if st.stopped then 0 else Joined.evaluate y A S (Prepared.rows x y S P N ps st.rough) st.mask

theorem split_score (x y A S P N : Nat) (st : Boundary) (ps qs : List Nat) :
    remaining x y A S P N st (ps ++ qs) =
      score x y A S P N st ps + remaining x y A S P N (forward x y A S st ps) qs := by
  cases st with
  | mk r m stopped =>
    cases stopped with
    | true => simp [remaining, score, forward]
    | false =>
      simp only [remaining, score, forward, Bool.false_eq_true, ↓reduceIte]
      rw [append_block, ← advance_eq (P := P) (N := N)]
      rfl

def terms : List (List Nat × Int) → List Nat
  | [] => []
  | (ps,_) :: rest => ps ++ terms rest

def total : List (List Nat × Int) → Int
  | [] => 0
  | (_,v) :: rest => v + total rest

noncomputable def Checked (x y A S P N : Nat) :
    Boundary → List (List Nat × Int) → Prop
  | _, [] => True
  | st, (ps,v) :: rest =>
    score x y A S P N st ps = v ∧ Checked x y A S P N (forward x y A S st ps) rest

theorem collect (x y A S P N : Nat) (st : Boundary) (rows : List (List Nat × Int))
    (ok : Checked x y A S P N st rows) :
    remaining x y A S P N st (terms rows) = total rows := by
  induction rows generalizing st with
  | nil =>
    cases st with
    | mk r m stopped => cases stopped <;> rfl
  | cons row rows ih =>
    rcases row with ⟨ps,v⟩
    change remaining x y A S P N st (ps ++ terms rows) = v + total rows
    rw [split_score, ok.1, ih _ ok.2]

end W844MiddleSlice4_1.ScalarBlockChain
#print axioms W844MiddleSlice4_1.ScalarBlockChain.advance_eq
#print axioms W844MiddleSlice4_1.ScalarBlockChain.split_score
#print axioms W844MiddleSlice4_1.ScalarBlockChain.collect
