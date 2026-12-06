import W51ForcedHalf
import W51SevenHistory

/-! Two adjacent prescribed period-two columns lock the half to their
west. At distance two from the inner column every temporal reading is
stationary. Nonwhite input forces an alternating stationary tail.
The local lock uses just three repetitions across the two columns. -/
namespace W51.WallTwoPhase

open W51.ForcedHalf

def col (w : Nat → Bool) (X : Nat → Nat → Bool) (k t : Nat) :=
  match k with
  | 0 => w t
  | j+1 => X t j

private theorem backward {w X} (ex : Evolves w X) (k t : Nat) :
    col w X (k+2) t=xor (col w X (k+1) (t+1)) (col w X (k+1) t || col w X k t) := by
  have inv (a b c : Bool) (eq : a=xor b c) : b=xor a c := by
    cases a <;> cases b <;> cases c <;> simp_all
  cases k with
  | zero => exact inv _ _ _ (ex.1 t)
  | succ k => exact inv _ _ _ (ex.2 t k)

private theorem lock_eq (w v a b : Bool) :
    xor (xor a (b || v)) (xor b (a || w) || a)=
      xor (xor b (a || w)) (xor a (b || v) || b) := by
  cases w <;> cases v <;> cases a <;> cases b <;> rfl

/-- No hypothesis at any other row or position is required. -/
theorem finite_lock {w X} (ex : Evolves w X) (k t : Nat)
    (w0 : col w X k (t+2)=col w X k t)
    (b0 : col w X (k+1) (t+2)=col w X (k+1) t)
    (b1 : col w X (k+1) (t+3)=col w X (k+1) (t+1)) :
    col w X (k+3) t=col w X (k+3) (t+1) := by
  rw [backward ex (k+1) t,backward ex (k+1) (t+1),backward ex k (t+1),
    backward ex k t,backward ex k (t+2),b1,b0,w0]
  exact lock_eq _ _ _ _

private theorem clocks {w X} (ex : Evolves w X) (wall : ∀ t, w (t+2)=w t)
    (boundary : ∀ t, X (t+2) 0=X t 0) (k t : Nat) :
    col w X k (t+2)=col w X k t := by
  have pair (n : Nat) : (∀ t, col w X n (t+2)=col w X n t) ∧
      (∀ t, col w X (n+1) (t+2)=col w X (n+1) t) := by
    induction n with
    | zero => exact ⟨wall,boundary⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      intro t
      rw [backward ex n (t+2),backward ex n t,show t+2+1=t+1+2 by omega,
        ih.2 (t+1),ih.2 t,ih.1 t]
  exact (pair k).1 t

theorem stationary_tail {w X} (ex : Evolves w X) (wall : ∀ t, w (t+2)=w t)
    (boundary : ∀ t, X (t+2) 0=X t 0) (k t : Nat) :
    X t (k+2)=X (t+1) (k+2) := by
  exact finite_lock ex k t (clocks ex wall boundary k t) (clocks ex wall boundary (k+1) t)
    (clocks ex wall boundary (k+1) (t+1))

private theorem pulse (w v a b : Bool) (on : (w || v || a || b)=true) :
    let x := xor b (a || w)
    let y := xor a (b || v)
    let z := xor y (x || a)
    xor z (z || x)=!z := by
  cases w <;> cases v <;> cases a <;> cases b <;> simp_all

theorem alternating_tail {w X} (ex : Evolves w X) (wall : ∀ t, w (t+2)=w t)
    (boundary : ∀ t, X (t+2) 0=X t 0) (t : Nat)
    (on : (w t || w (t+1) || X t 0 || X (t+1) 0)=true) (k : Nat) :
    X t (k+3)=!X t (k+2) := by
  have stable := stationary_tail ex wall boundary
  induction k with
  | zero =>
    have f1 := backward ex 0 t
    have f2 := backward ex 0 (t+1)
    have f3 := backward ex 1 t
    have f4 := backward ex 2 t
    change X t 1=xor (X (t+1) 0) (X t 0 || w t) at f1
    change X (t+1) 1=xor (X (t+2) 0) (X (t+1) 0 || w (t+1)) at f2
    rw [boundary t] at f2
    change X t 2=xor (X (t+1) 1) (X t 1 || X t 0) at f3
    change X t 3=xor (X (t+1) 2) (X t 2 || X t 1) at f4
    rw [←stable 0 t,f3,f2,f1] at f4
    rw [f4,f3,f2,f1]
    exact pulse _ _ _ _ on
  | succ k ih =>
    have inv := backward ex (k+3) t
    change X t (k+4)=xor (X (t+1) (k+3)) (X t (k+3) || X t (k+2)) at inv
    rw [←stable (k+1) t,ih] at inv
    change X t (k+4)=!X t (k+3)
    rw [inv,ih]
    cases X t (k+2) <;> rfl

private def witness (t : Nat) : Nat → Bool
  | 0 => false
  | 1 => alternating t
  | j+2 => !alternating j

theorem distance_sharp : ∃ (w : Nat → Bool) (X : Nat → Nat → Bool),
    Evolves w X ∧ (∀ t, w (t+2)=w t) ∧ (∀ t, X (t+2) 0=X t 0) ∧ X 0 1≠X 1 1 := by
  refine ⟨alternating,witness,?_,?_,fun _ => rfl,by decide⟩
  · constructor
    · intro t
      change false=xor (alternating t) (false || alternating t)
      cases alternating t <;> rfl
    · intro t j
      cases j with
      | zero =>
        change !alternating t=xor true (alternating t || false)
        cases alternating t <;> rfl
      | succ j =>
        cases j with
        | zero =>
          change true=xor false (true || alternating t)
          rfl
        | succ k =>
          change !(!alternating k)=xor (!(!(!alternating k))) (!(!alternating k) || !alternating k)
          cases alternating k <;> rfl
  · intro t
    change !(!alternating t)=alternating t
    cases alternating t <;> rfl

/-- A global trajectory that repeats after two ticks is stationary. -/
theorem two_fixed {X : Nat → Int → Bool} (ex : W51.SevenHistory.Evolves X)
    (per : ∀ t c, X (t+2) c=X t c) (t : Nat) (c : Int) : X (t+1) c=X t c := by
  let Y (u j : Nat) := X u (c+2-(j:Int))
  let w (u : Nat) := X u (c+3)
  have h : Evolves w Y := by
    constructor
    · intro u
      have rule := ex u (c+2)
      simpa only [w,Y,Int.natCast_zero,Int.natCast_one,Int.sub_zero,
        show c+2-1=c+1 by omega,show c+2+1=c+3 by omega] using rule
    · intro u j
      have rule := ex u (c+2-((j+1:Nat):Int))
      rw [show c+2-((j+1:Nat):Int)-1=c+2-((j+2:Nat):Int) by omega,
        show c+2-((j+1:Nat):Int)+1=c+2-(j:Int) by omega] at rule
      exact rule
  have eq := stationary_tail h (fun z => per z _) (fun z => per z _) 0 t
  change X t (c+2-2)=X (t+1) (c+2-2) at eq
  rw [show c+2-2=c by omega] at eq
  exact eq.symm

#print axioms distance_sharp
#print axioms finite_lock
#print axioms stationary_tail
#print axioms alternating_tail
#print axioms two_fixed
end W51.WallTwoPhase
