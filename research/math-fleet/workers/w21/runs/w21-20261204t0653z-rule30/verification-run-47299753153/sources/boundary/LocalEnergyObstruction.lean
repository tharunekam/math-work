import Mathlib

/-!
A limitation of one proposed proof strategy, not a proof of Rule 30 Q01.

The low bit is first. A window starts at a nonnegative index of a finite list
and reads towards increasing indices, with false padding at the high end.
No windows beginning at negative indices occur. Weights may depend on index
parity and are nonnegative. The energy below is the finite sum over indices
strictly below the list length. For its interpretation as the infinite sum
over all nonnegative indices, additionally give the all-false window weight 0.

The zero-driven left-half update sends [1,1] to [0,1,1], then to [1,0,1,1].
The two-step output prepends two bits to the original list. Consequently
every old window reappears with its old parity and two nonnegative terms are
added. Such an energy cannot strictly descend on every odd-to-odd two-step
transition. This does not exclude potentials restricted to longer-lived
states, history-dependent potentials, or weights that are allowed to be
negative with a separate lower-bound argument.
-/

namespace MathFleetW21Rule30.BoundaryResearch

def window (r : Nat) (xs : List Bool) : List Bool :=
  (xs ++ List.replicate r false).take r

def energy (r : Nat) (evenWeight oddWeight : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: bs => evenWeight (window r (b :: bs)) + energy r oddWeight evenWeight bs

theorem energy_prepend_two (r : Nat) (we wo : List Bool → ℝ)
    (he : ∀ v, 0 ≤ we v) (ho : ∀ v, 0 ≤ wo v)
    (a b : Bool) (xs : List Bool) :
    energy r we wo xs ≤ energy r we wo (a :: b :: xs) := by
  simp only [energy]
  have h₁ := he (window r (a :: b :: xs))
  have h₂ := ho (window r (b :: xs))
  linarith

/-- One zero-driven left update, with a given bit on the right of the list.
The final extra bit accounts for the advancing left edge. -/
def stepAux (right : Bool) : List Bool → List Bool
  | [] => if right then [true] else []
  | a :: rest => xor (rest.headD false) (a || right) :: stepAux a rest

def step (xs : List Bool) : List Bool := stepAux false xs

theorem step_three : step [true, true] = [false, true, true] := by decide

theorem step_six : step [false, true, true] = [true, false, true, true] := by decide

theorem two_step_prefix_extension :
    step (step [true, true]) = [true, false] ++ [true, true] := by decide

theorem no_uniform_strict_descent (r : Nat) (we wo : List Bool → ℝ)
    (he : ∀ v, 0 ≤ we v) (ho : ∀ v, 0 ≤ wo v) :
    ¬ ∀ xs : List Bool, xs.headD false = true →
      (step (step xs)).headD false = true →
      energy r we wo (step (step xs)) < energy r we wo xs := by
  intro h
  have decrease := h [true, true] (by decide) (by decide)
  rw [two_step_prefix_extension] at decrease
  have increase := energy_prepend_two r we wo he ho true false [true, true]
  exact (not_lt_of_ge increase) decrease

end MathFleetW21Rule30.BoundaryResearch
