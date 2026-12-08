import Mathlib

namespace OMA.AllDegreeSimultaneous

/-- Leading-coefficient Weyl inverse budgets with a fixed degree increment. -/
def scalarExponent (s:ℕ):ℕ:=64*16^(s-2)

theorem scalarExponent_next {s:ℕ} (base:2≤ s) : scalarExponent (s+1)=16*scalarExponent s := by
  unfold scalarExponent
  rw [show s+1-2=(s-2)+1 by omega,pow_succ]
  ring

theorem scalarExponent_room {s:ℕ} (base:2≤ s) : 3*(s+1)+12≤ scalarExponent s := by
  induction s,base using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [scalarExponent_next hs];omega

/-- Exact integer comparison at the primitive-denominator and extreme-
hit step, before passing to the next scalar degree. -/
theorem scalar_descent_exponents {s:ℕ} (base:2≤ s) :
    6*scalarExponent s+6≤ scalarExponent (s+1) ∧
    9*scalarExponent s+3*(s+1)+12≤ scalarExponent (s+1) := by
  have room:=scalarExponent_room base
  rw [scalarExponent_next base]
  omega

/-- Every lower-rank Gaussian step remains inside the sharp scalar
horizon, for any list size and any current rank. -/
theorem rank_horizon_room {s J j:ℕ} (base:2≤ s) (steps:j≤J) :
    8*scalarExponent s+(3*scalarExponent s+5)*j≤16*scalarExponent s*(J+1) := by
  have room:=scalarExponent_room base
  have sm:3*scalarExponent s+5≤16*scalarExponent s:=by omega
  have cut:=Nat.mul_le_mul sm steps
  calc
    _ ≤ 8*scalarExponent s+16*scalarExponent s*J:=Nat.add_le_add_left cut _
    _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one];omega

/-- The rescaled dropped normal component is at most one after a genuine
q-fold index lift, in arbitrary degree. -/
theorem rank_error_exponents (s A:ℕ) :
    (3*A+2)*(s-1)+(3*A+1)+1≤(3*A+4)*s ∨ s=0 := by
  cases s with
  | zero=>exact Or.inr rfl
  | succ t=>
    left
    simp only [Nat.succ_sub_one]
    nlinarith

end OMA.AllDegreeSimultaneous
