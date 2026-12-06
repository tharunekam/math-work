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

def section (s : Nat → Pair) (j : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => s j::section s (j+1) k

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
    dispatch (section s (j+1) k) (s j).2=section (lower s) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change lower s j::dispatch (section s ((j+1)+1) k) (s (j+1)).2=
      lower s j::section (lower s) (j+1) k
    rw [ih (j+1)]

private theorem section_length (s : Nat → Pair) (j k : Nat) : (section s j k).length=k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [section,List.length_cons,ih]

def Matches (k : Nat) (b : Bool) (h : Nat) :=
  EqualAfter h (section (left b) 0 k) (section (right b) 0 k)

theorem reduction (k h : Nat) (b : Bool) : Matches (k+1) b (h+1) ↔ Matches k (!b) h := by
  have phases : phase (left b 0)=phase (right b 0) := by cases b <;> rfl
  change EqualAfter (h+1) (left b 0::section (left b) (0+1) k)
    (right b 0::section (right b) (0+1) k) ↔ _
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
    have flip : !(choice (n+1))=choice n := by simp [choice]
    rw [flip] at prior
    exact ih prior

theorem exact_delay (n : Nat) :
    ∃ a b : List Pair, a.length=n+1 ∧ b.length=n+1 ∧ EqualAfter (n+1) a b ∧
      ∀ h, h≤n → ¬EqualAfter h a b := by
  let a := section (left (choice n)) 0 (n+1)
  let b := section (right (choice n)) 0 (n+1)
  refine ⟨a,b,section_length _ _ _,section_length _ _ _,cleared (n+1) (choice n),?_⟩
  intro h bound earlier
  exact survives n (wait_longer h n a b earlier bound)

#print axioms reduction
#print axioms cleared
#print axioms survives
#print axioms exact_delay
end W51.WallDiagonalSharp
