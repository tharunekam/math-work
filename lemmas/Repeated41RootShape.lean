module
prelude
public import Repeated41RootArithmetic
import Init.Omega

public section
namespace Repeated41RootArithmetic

theorem binary_excludes (a : Nat) (ha : 0 < a) (no25 : ¬ 25 ∣ 2^a+1) :
    (¬ 2 ∣ 2^a+1) ∧ (¬ 41 ∣ 2^a+1) := by
  refine ⟨?_, fun dv => no25 (twentyFive_of_fortyOne a dv)⟩
  have h := Nat.two_pow_mod_two_eq_zero.mpr ha
  omega

private theorem power_mod_four (e : Nat) : 41^e%4=1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem repeated_shape (e : Nat) : ∃ u : Nat,
    1+41^e = 2*u ∧ 0<u ∧ (¬ 2 ∣ u) ∧ (¬ 41 ∣ u) := by
  let m := 1+41^e
  let u := m/2
  have mr : m%4=2 := by dsimp [m]; have := power_mod_four e; omega
  have m41 : ¬ 41 ∣ m := by
    cases e with
    | zero => decide
    | succ k => dsimp [m]; rw [Nat.pow_succ]; omega
  have doubled : m=2*u := by dsimp [u]; omega
  refine ⟨u,doubled,?_,?_,?_⟩
  · dsimp [u]; omega
  · omega
  · intro dv
    apply m41
    rw [doubled]
    exact Nat.dvd_mul_left_of_dvd dv 2

end Repeated41RootArithmetic
#print axioms Repeated41RootArithmetic.binary_excludes
#print axioms Repeated41RootArithmetic.repeated_shape
