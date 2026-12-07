prelude
import Init.Omega
import Init.TacticsExtra
import Std.Sat.CNF.Basic

namespace W868.SequentialCounter

open Std.Sat

/-- Number of true source literals at positions strictly below `n`. -/
def countPrefix (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPrefix a n + (a n).toNat

private theorem prefix_mono (a : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    countPrefix a m ≤ countPrefix a n := by
  induction n with
  | zero =>
    have e : m = 0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
      exact Nat.le_refl _
    · have prev := ih (by omega)
      simp only [countPrefix]
      omega

/-- Lower bounds are encoded as upper bounds on negated source literals. -/
theorem prefix_flip (a : Nat → Bool) (n : Nat) :
    countPrefix (fun i => !(a i)) n + countPrefix a n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hx : a n <;> simp only [countPrefix, hx, Bool.not_false, Bool.not_true,
      Bool.toNat_true, Bool.toNat_false] <;> omega

/-- `threshold r j` corresponds to the Python `threshold(r, j + 1)`.
Source indices and columns here start at zero. -/
inductive Cell where
  | input (index : Nat)
  | threshold (level column : Nat)

def extension (a : Nat → Bool) : Cell → Bool
  | .input i => a i
  | .threshold r j => decide (r ≤ countPrefix a (j + r))

/-- All four kinds of rows emitted by the general branch of `bounded`.
The first three rules are valid for arbitrary indices. The forbidden overflow
row requires the indexed literal to belong to the finite input. -/
inductive CounterRow (n bound : Nat) : CNF.Clause Cell → Prop
  | first (j : Nat) : CounterRow n bound [(.input j,false),(.threshold 1 j,true)]
  | carry (r j : Nat) : CounterRow n bound [(.threshold r j,false),(.threshold r (j+1),true)]
  | step (r j : Nat) : CounterRow n bound
      [(.input (j+r),false),(.threshold r j,false),(.threshold (r+1) j,true)]
  | cut (j : Nat) (inside : j+bound<n) :
      CounterRow n bound [(.input (j+bound),false),(.threshold bound j,false)]

private theorem implies2 (a b : Bool) (h : a = true → b = true) :
    (a == false || (b == true || false)) = true := by
  cases a <;> cases b <;> simp_all

private theorem implies3 (a b c : Bool) (h : a = true → b = true → c = true) :
    (a == false || (b == false || (c == true || false))) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem forbids2 (a b : Bool) (h : a = true → b = true → False) :
    (a == false || (b == false || false)) = true := by
  cases a <;> cases b <;> simp_all

/-- Every semantic input obeying the cardinality upper bound extends to an
assignment satisfying every sequential-counter row in the actual CNF sense. -/
theorem row_satisfied {n bound : Nat} (a : Nat → Bool) (cap : countPrefix a n ≤ bound)
    {clause : CNF.Clause Cell} (row : CounterRow n bound clause) :
    clause.eval (extension a) = true := by
  cases row with
  | first j =>
    apply implies2
    intro h
    apply decide_eq_true
    change a j = true at h
    change 1 ≤ countPrefix a (j+1)
    simp only [countPrefix,h,Bool.toNat_true]
    omega
  | carry r j =>
    apply implies2
    intro h
    have before : r ≤ countPrefix a (j+r) := of_decide_eq_true h
    apply decide_eq_true
    exact Nat.le_trans before (prefix_mono a (by omega : j+r ≤ (j+1)+r))
  | step r j =>
    apply implies3
    intro x t
    change a (j+r) = true at x
    have before : r ≤ countPrefix a (j+r) := of_decide_eq_true t
    apply decide_eq_true
    change r+1 ≤ countPrefix a (j+(r+1))
    rw [← Nat.add_assoc, countPrefix, x]
    simp only [Bool.toNat_true]
    omega
  | cut j inside =>
    apply forbids2
    intro x t
    change a (j+bound) = true at x
    have before : bound ≤ countPrefix a (j+bound) := of_decide_eq_true t
    have after := prefix_mono a (by omega : j+bound+1 ≤ n)
    simp only [countPrefix,x,Bool.toNat_true] at after
    omega

/-- `enforce_count` removes literals with fixed truth values. The lower
branch counts negated free literals after subtracting the fixed true ones. -/
theorem simplify_bounds (a : Nat → Bool) (length fixed limit : Nat) :
    (fixed + countPrefix a length ≤ limit →
      fixed ≤ limit ∧ countPrefix a length ≤ limit - fixed) ∧
    (limit ≤ fixed + countPrefix a length →
      countPrefix (fun i => !(a i)) length ≤ length - (limit - fixed)) := by
  have flip := prefix_flip a length
  omega

end W868.SequentialCounter

#print axioms W868.SequentialCounter.row_satisfied
#print axioms W868.SequentialCounter.simplify_bounds
