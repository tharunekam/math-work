module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
namespace A154258.Gaps

variable {K : Type*} [Field K]

def invariant (x y : K) : K := y^2-x*y-x^2

theorem invariant_step (x y : K) : invariant y (x+y) = -invariant x y := by
  unfold invariant
  ring

def fibInvariant (K : Type*) [Field K] (n : Nat) : K :=
  invariant (Nat.fib n : K) (Nat.fib (n+1) : K)

theorem fibInvariant_succ (n : Nat) : fibInvariant K (n+1) = -fibInvariant K n := by
  change invariant (Nat.fib (n+1) : K) (Nat.fib (n+2) : K) = _
  rw [Nat.fib_add_two,Nat.cast_add]
  exact invariant_step _ _

theorem fibInvariant_six (n : Nat) : fibInvariant K (n+6) = fibInvariant K n := by
  change fibInvariant K ((((((n+1)+1)+1)+1)+1)+1) = _
  simp only [fibInvariant_succ,neg_neg]

theorem fibInvariant_phase (r j : Nat) : fibInvariant K (r+6*j) = fibInvariant K r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,fibInvariant_six,ih]

/-- A horizontal line meets a Cassini conic in at most two states. -/
theorem ordinary_fiber {x y v : K} (h : invariant x y = invariant x v) :
    y=v ∨ y=x-v := by
  unfold invariant at h
  have prod : (y-v)*(y+v-x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp prod with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · right
    linear_combination hz

def signedEq (x y u v : K) : Prop := (x=u ∧ y=v) ∨ (x= -u ∧ y= -v)

/-- The square of the first coordinate has at most two fibres after
identifying a state with its simultaneous negative. -/
theorem signed_square_fiber {x y u v : K}
    (hs : x^2=u^2) (h : invariant x y = invariant u v) :
    signedEq x y u v ∨ signedEq x y u (u-v) := by
  have prod : (x-u)*(x+u) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp prod with pos | neg
  · have hx : x=u := sub_eq_zero.mp pos
    subst x
    rcases ordinary_fiber h with hy | hy
    · exact Or.inl (Or.inl ⟨rfl,hy⟩)
    · exact Or.inr (Or.inl ⟨rfl,hy⟩)
  · have hx : x= -u := by linear_combination neg
    subst x
    have same : invariant u (-y) = invariant u v := by
      unfold invariant at h ⊢
      linear_combination h
    rcases ordinary_fiber same with hy | hy
    · exact Or.inl (Or.inr ⟨rfl,by linear_combination -hy⟩)
    · exact Or.inr (Or.inr ⟨rfl,by linear_combination -hy⟩)

end A154258.Gaps
#print axioms A154258.Gaps.fibInvariant_phase
#print axioms A154258.Gaps.signed_square_fiber
