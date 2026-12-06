import BosePhaseWindow

/-! Scalar laps and linear forms for short certificates of consecutive trace windows. -/

namespace W91.BosePhaseLaps

open W91.BosePhaseWindow

variable {F : Type*} [Field F]

abbrev State (F : Type*) := F × F

abbrev atTime (t n : F) (s : State F) (i : ℕ) : State F :=
  states t n s.1 s.2 i

def step (t n : F) (s : State F) : State F :=
  (s.2, t*s.2-n*s.1)

def scale (z : F) (s : State F) : State F := (z*s.1,z*s.2)

theorem atTime_add (t n : F) (s : State F) (a b : ℕ) :
    atTime t n s (a+b) = atTime t n (atTime t n s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (step t n) ih

theorem atTime_scale (t n z : F) (s : State F) (i : ℕ) :
    atTime t n (scale z s) i = scale z (atTime t n s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step t n (atTime t n (scale z s) i) = scale z (step t n (atTime t n s i))
    rw [ih]
    apply Prod.ext
    · rfl
    · simp only [step,scale]
      ring

/-- The second lap is a scalar copy of the first. The final site is the first
coordinate of the twice-scaled starting point. -/
theorem avoid_of_scalar_lap (t n z : F) (s : State F) (d : ℕ)
    (hlap : atTime t n s d = scale z s)
    (hsafe : ∀ i < d, (atTime t n s i).1 ≠ 1 ∧ z*(atTime t n s i).1 ≠ 1)
    (hfinal : z*(z*s.1) ≠ 1) :
    ∀ i : Fin (2*d+1), (atTime t n s i.val).1 ≠ 1 := by
  have shift (i : ℕ) : atTime t n s (d+i) = scale z (atTime t n s i) := by
    rw [atTime_add,hlap,atTime_scale]
  intro i
  by_cases hfirst : i.val < d
  · exact (hsafe i.val hfirst).1
  by_cases hsecond : i.val < d+d
  · have hj : i.val-d < d := by omega
    have hi : i.val = d+(i.val-d) := by omega
    calc
      (atTime t n s i.val).1 = (atTime t n s (d+(i.val-d))).1 :=
        congrArg (fun k => (atTime t n s k).1) hi
      _ = z*(atTime t n s (i.val-d)).1 := congrArg Prod.fst (shift (i.val-d))
      _ ≠ 1 := (hsafe _ hj).2
  · have hi : i.val = d+d := by have := i.isLt; omega
    rw [hi,shift,hlap]
    exact hfinal

def dot (c s : State F) : F := c.1*s.1+c.2*s.2

def nextForm (t n : F) (c : State F) : State F := (-n*c.2,c.1+t*c.2)

def form (t n : F) : ℕ → State F
  | 0 => (1,0)
  | i+1 => nextForm t n (form t n i)

/-- A short list of forms can be reused at each block start. -/
theorem dot_form (t n : F) (s : State F) (i : ℕ) :
    dot (form t n i) s = (atTime t n s i).1 := by
  induction i generalizing s with
  | zero => simp [dot,form,atTime,states]
  | succ i ih =>
    have hstep : atTime t n s (i+1) = atTime t n (step t n s) i := by
      have hone : atTime t n s 1 = step t n s := by
        rcases s with ⟨u, v⟩
        rfl
      simpa only [Nat.one_add, Nat.succ_eq_add_one, hone] using atTime_add t n s 1 i
    calc
      dot (form t n (i+1)) s = dot (form t n i) (step t n s) := by
        simp only [form,dot,nextForm,step]
        ring
      _ = (atTime t n (step t n s) i).1 := ih _
      _ = (atTime t n s (i+1)).1 := congrArg Prod.fst hstep.symm

/-- Two rows of coefficients advance a start state across an entire block. -/
theorem jump_eq (t n : F) (s : State F) (i : ℕ) :
    (dot (form t n i) s,dot (form t n (i+1)) s) = atTime t n s i := by
  exact Prod.ext (dot_form t n s i) (dot_form t n s (i+1))

/-- Induction certifies all supplied coefficient pairs by adjacent checks. -/
theorem forms_eq (t n : F) (c : ℕ → State F) (B : ℕ) (hzero : c 0 = (1,0))
    (hnext : ∀ i < B, c (i+1) = nextForm t n (c i)) :
    ∀ i ≤ B, c i = form t n i := by
  intro i
  induction i with
  | zero => exact fun _ => hzero
  | succ i ih =>
    intro hi
    exact (hnext i (by omega)).trans (congrArg (nextForm t n) (ih (by omega)))

end W91.BosePhaseLaps
