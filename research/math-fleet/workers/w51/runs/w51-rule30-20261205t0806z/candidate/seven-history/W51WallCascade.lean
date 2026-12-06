import Init

/-! A spatial synchronization word for every finite stack of inverse
Rule 30 steps. One inverse stage has the familiar 010 synchronization
property characterized in the sponsor's Rule30PreimageResetLanguage.
Troy Lowry's PR 60 and the coinailyzer-swarm staircase argument use
resets scheduled in prescribed reference rows. Here we construct one
terminal spatial word explicitly for each depth. After four bits
we know both bits of that stage. Its left-permutivity then lets us
program the word that synchronizes the remaining stages. -/
namespace W51.WallCascade

abbrev Pair := Bool × Bool

def advance (s : Pair) (y : Bool) : Pair := (s.2,xor y (s.2 || s.1))

def dispatch : List Pair → Bool → List Pair
  | [],_ => []
  | s::ss,y => advance s y::dispatch ss s.2

def run : List Bool → List Pair → List Pair
  | [],ss => ss
  | y::ys,ss => run ys (dispatch ss y)

def headRun : List Bool → Pair → Pair
  | [],s => s
  | y::ys,s => headRun ys (advance s y)

def emit : List Bool → Pair → List Bool
  | [],_ => []
  | y::ys,s => s.2::emit ys (advance s y)

theorem dispatch_length (ss : List Pair) (y : Bool) : (dispatch ss y).length=ss.length := by
  induction ss generalizing y with
  | nil => rfl
  | cons s ss ih => simp only [dispatch,List.length_cons,ih]

theorem run_length (ys : List Bool) (ss : List Pair) : (run ys ss).length=ss.length := by
  induction ys generalizing ss with
  | nil => rfl
  | cons y ys ih => rw [run,ih,dispatch_length]

theorem append_run (u v : List Bool) (ss : List Pair) : run (u++v) ss=run v (run u ss) := by
  induction u generalizing ss with
  | nil => rfl
  | cons y u ih => exact ih (dispatch ss y)

theorem peel (ys : List Bool) (s : Pair) (ss : List Pair) :
    run ys (s::ss)=headRun ys s::run (emit ys s) ss := by
  induction ys generalizing s ss with
  | nil => rfl
  | cons y ys ih => exact ih (advance s y) (dispatch ss s.2)

def one := [false,true,false,false]

private theorem resets_one (s : Pair) : headRun one s=(true,true) := by
  obtain ⟨left,right⟩ := s
  cases left <;> cases right <;> rfl

/-- Feed a chosen input stream to the stages below a known first
stage. Its pre-existing boundary bit is emitted on the first tick. -/
def program : Pair → List Bool → List Bool
  | _,[] => [false]
  | s,b::bs => xor b (s.2 || s.1)::program (s.2,b) bs

private theorem advance_program (s : Pair) (b : Bool) :
    advance s (xor b (s.2 || s.1))=(s.2,b) := by
  cases s with
  | mk x z => cases x <;> cases z <;> cases b <;> rfl

theorem emitted (s : Pair) (ys : List Bool) : emit (program s ys) s=s.2::ys := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => rw [program,emit,advance_program,ih]

private theorem program_length (s : Pair) (ys : List Bool) : (program s ys).length=ys.length+1 := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => simp only [program,List.length_cons,ih]

def reset : Nat → List Bool
  | 0 => []
  | k+1 => one++program (true,true) (reset k)

theorem reset_length (k : Nat) : (reset k).length=5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reset,List.length_append,program_length,ih,show one.length=4 by rfl]
    omega

private theorem across (k : Nat) (s : Pair) (ss : List Pair) :
    run (reset (k+1)) (s::ss)=
      headRun (program (true,true) (reset k)) (true,true)::
        run (reset k) (dispatch (run (emit one s) ss) true) := by
  rw [reset,append_run,peel,resets_one,peel,emitted] <;> rfl

/-- The word is independent of the wall history and of the initial
bits of all k inverse stages. Its length is at most five per stage. -/
theorem synchronizes (k : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    run (reset k) a=run (reset k) b := by
  induction k generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp_all
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons u a =>
      cases b with
      | nil => simp at hb
      | cons v b =>
        rw [across,across]
        apply congrArg (List.cons _)
        apply ih
        · rw [dispatch_length,run_length]
          change a.length+1=k+1 at ha
          omega
        · rw [dispatch_length,run_length]
          change b.length+1=k+1 at hb
          omega

#print axioms append_run
#print axioms emitted
#print axioms reset_length
#print axioms synchronizes
end W51.WallCascade
