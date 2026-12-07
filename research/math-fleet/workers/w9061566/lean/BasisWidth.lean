import DigitProgram
import BasisCount

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- A cofinite two-term basis recognized on its finite prefix by a
nondeterministic digit program satisfies the quantitative width obstruction.
The program may be chosen independently at each cutoff. -/
theorem basisWidth {B W M : Nat} (pos : 0 < B)
    (A : Nat → Prop) (lo N : Nat)
    (basis : ∀ t, lo ≤ t → ∃ x y, A x ∧ A y ∧ x + y = t)
    (p : Program) (good : valid B p) (start : Nat)
    (complete : ∀ x, x < N → A x → runs B W p start x)
    (cap : Bounded (runs B W p start) M) :
    N - lo ≤ (W ^ layers p)^2 * ((2*B-1)^M.log2*M) := by
  obtain ⟨X, hx, mem, lower, _⟩ := Erdos28.Basis.prefix_lower A lo N basis
  apply Nat.le_trans lower
  apply widthBound pos p good start X hx _ cap
  intro x h
  obtain ⟨hlt, ha⟩ := (mem x).mp h
  exact complete x hlt ha

#print axioms basisWidth
end Erdos28.DigitProgram
