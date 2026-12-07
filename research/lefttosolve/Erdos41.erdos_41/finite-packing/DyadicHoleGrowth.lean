module
prelude
public import Init.Classical
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.DyadicHoleGrowth

/-- If every successive energy grows by a rational factor, then their endpoint
ratio grows by the corresponding power. The intermediate energies may vanish. -/
theorem iterate (E : Nat → Nat) (a b n : Nat)
    (steps : ∀ i < n, a * E i ≤ b * E (i+1)) :
    a^n * E 0 ≤ b^n * E n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have old := ih (fun i h => steps i (by omega))
    have new := steps n (by omega)
    calc
      a^(n+1) * E 0 = a * (a^n * E 0) := by rw [Nat.pow_succ]; grind
      _ ≤ a * (b^n * E n) := Nat.mul_le_mul_left a old
      _ = b^n * (a * E n) := by grind
      _ ≤ b^n * (b * E (n+1)) := Nat.mul_le_mul_left (b^n) new
      _ = b^(n+1) * E (n+1) := by rw [Nat.pow_succ]; grind

/-- An exact integer endpoint cap forces a small-increment block, without
division or logarithms. Common scaling clears any histogram denominators. -/
theorem exists_small (E : Nat → Nat) (a b n : Nat)
    (cap : b^n * E n < a^n * E 0) :
    ∃ i < n, b * E (i+1) ≤ a * E i := by
  apply Classical.byContradiction
  intro fail
  have steps : ∀ i < n, a * E i ≤ b * E (i+1) := by
    intro i h
    apply Classical.byContradiction
    intro no
    exact fail ⟨i,h,by omega⟩
  have packed := iterate E a b n steps
  omega

end Erdos41.DyadicHoleGrowth
#print axioms Erdos41.DyadicHoleGrowth.iterate
#print axioms Erdos41.DyadicHoleGrowth.exists_small
