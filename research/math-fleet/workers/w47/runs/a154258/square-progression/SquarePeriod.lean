module

prelude
public import FiftyBase
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.RCases
import Init.Omega

@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def residues (m n : Nat) : Nat × Nat :=
  ((fibPair n).1 % m, (fibPair n).2 % m)

def advance (m : Nat) (z : Nat × Nat) : Nat × Nat := (z.2, (z.1+z.2)%m)

theorem advance_residues (m n : Nat) : residues m (n+1) = advance m (residues m n) := by
  apply Prod.ext
  · rfl
  · exact Nat.add_mod _ _ _

theorem from_return {m T : Nat} (ret : residues m T = residues m 0) (n : Nat) :
    residues m (n+T) = residues m n := by
  induction n with
  | zero => simpa using ret
  | succ n ih =>
    rw [show n+1+T=(n+T)+1 by omega, advance_residues, ih, advance_residues]

theorem reduce_period {m T : Nat} (ret : residues m T = residues m 0) (n : Nat) :
    residues m n = residues m (n%T) := by
  have blocks (a k : Nat) : residues m (a+T*k) = residues m a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, from_return ret, ih]
  simpa only [Nat.mod_add_div] using blocks (n%T) (n/T)

end A154258.SquareProgression
#print axioms A154258.SquareProgression.reduce_period
