import W51WallDiagonal

/-! The depth bound in the diagonal criterion is exact at every positive
depth. Two finite-support, period-two families of stacks witness this.
Removing the first stage and advancing on its forced output interchanges
the two families, so the last distinction survives for k−1 cells. -/
namespace W51.WallDiagonalSharp

open W51.WallCascade W51.WallDiagonal

def left (b : Bool) : Nat → Pair
  | 0 => (true,b)
  | 1 => (false,true)
  | _+2 => (false,false)

def right (b : Bool) : Nat → Pair
  | 0 => (!b,b)
  | 1 => (true,b)
  | 2 => (false,true)
  | _+3 => (false,false)

def towerSection (s : Nat → Pair) (j : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => s j::towerSection s (j+1) k

def lower (s : Nat → Pair) (j : Nat) := advance (s (j+1)) (s j).2

private theorem lower_left (b : Bool) : lower (left b)=left (!b) := by
  funext j
  cases j with
  | zero => cases b <;> rfl
  | succ j =>
    cases j with
    | zero => cases b <;> rfl
    | succ j => cases b <;> rfl

private theorem lower_right (b : Bool) : lower (right b)=right (!b) := by
  funext j
  cases j with
  | zero => cases b <;> rfl
  | succ j =>
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      cases j with
      | zero => cases b <;> rfl
      | succ j => cases b <;> rfl

private theorem scan (s : Nat → Pair) (j k : Nat) :
    dispatch (towerSection s (j+1) k) (s j).2=towerSection (lower s) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change lower s j::dispatch (towerSection s ((j+1)+1) k) (s (j+1)).2=
      lower s j::towerSection (lower s) (j+1) k
    rw [ih (j+1)]

private theorem section_length (s : Nat → Pair) (j k : Nat) : (towerSection s j k).length=k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [towerSection,List.length_cons,ih]

def Matches (k : Nat) (b : Bool) (h : Nat) :=
  EqualAfter h (towerSection (left b) 0 k) (towerSection (right b) 0 k)

theorem reduction (k h : Nat) (b : Bool) : Matches (k+1) b (h+1) ↔ Matches k (!b) h := by
  have phases : phase (left b 0)=phase (right b 0) := by cases b <;> rfl
  change EqualAfter (h+1) (left b 0::towerSection (left b) (0+1) k)
    (right b 0::towerSection (right b) (0+1) k) ↔ _
  rw [step,scan,scan,lower_left,lower_right]
  exact ⟨fun m => m.2,fun m => ⟨phases,m⟩⟩

theorem cleared (k : Nat) (b : Bool) : Matches k b k := by
  induction k generalizing b with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact (reduction k k b).mpr (ih (!b))

def choice : Nat → Bool
  | 0 => true
  | n+1 => !(choice n)

theorem survives (n : Nat) : ¬Matches (n+1) (choice n) n := by
  induction n with
  | zero =>
    intro all
    have same := all [] rfl
    exact (by decide : left true 0::[]≠right true 0::[]) same
  | succ n ih =>
    intro all
    have prior := (reduction (n+1) n (choice (n+1))).mp all
    have flip : (!(choice (n+1)))=choice n := by simp [choice]
    rw [flip] at prior
    exact ih prior

private theorem emit_size (s : Pair) (xs : List Bool) : (emit xs s).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [emit,List.length_cons,ih]

/-- Every word of length one less than the depth still distinguishes
the supplied pair, even if the observer chooses its bits adaptively. -/
theorem every_short_word (n : Nat) (xs : List Bool) (len : xs.length=n) :
    run xs (towerSection (left (choice n)) 0 (n+1))≠
      run xs (towerSection (right (choice n)) 0 (n+1)) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => decide
    | cons x xs => simp at len
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      intro equality
      let b := choice (n+1)
      have response (q bit : Bool) : advance (left q 0) bit=advance (right q 0) bit := by
        cases q <;> cases bit <;> rfl
      change run (x::xs) (left b 0::towerSection (left b) (0+1) (n+1))=
        run (x::xs) (right b 0::towerSection (right b) (0+1) (n+1)) at equality
      rw [peel,peel] at equality
      have tails := (List.cons.inj equality).2
      change run (emit xs (advance (left b 0) x))
        (dispatch (towerSection (left b) (0+1) (n+1)) (left b 0).2)=
        run (emit xs (advance (right b 0) x))
        (dispatch (towerSection (right b) (0+1) (n+1)) (right b 0).2) at tails
      rw [scan,scan,lower_left,lower_right,← response b x] at tails
      have flip : (!b)=choice n := by dsimp only [b,choice]; cases choice n <;> rfl
      rw [flip] at tails
      have nxs : xs.length=n := by change xs.length+1=n+1 at len; omega
      exact ih _ ((emit_size _ xs).trans nxs) tails

theorem exact_delay (n : Nat) :
    ∃ a b : List Pair, a.length=n+1 ∧ b.length=n+1 ∧ EqualAfter (n+1) a b ∧
      ∀ h, h≤n → ¬EqualAfter h a b := by
  let a := towerSection (left (choice n)) 0 (n+1)
  let b := towerSection (right (choice n)) 0 (n+1)
  refine ⟨a,b,section_length _ _ _,section_length _ _ _,cleared (n+1) (choice n),?_⟩
  intro h bound earlier
  exact survives n (wait_longer h n a b earlier bound)

#print axioms reduction
#print axioms cleared
#print axioms survives
#print axioms every_short_word
#print axioms exact_delay
end W51.WallDiagonalSharp
