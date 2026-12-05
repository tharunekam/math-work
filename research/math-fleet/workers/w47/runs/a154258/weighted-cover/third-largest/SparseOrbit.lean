prelude
import Init.Grind
import Init.Data.List.Lemmas
import Init.Omega

open Lean.Grind

namespace A154258.SparseOrbit

variable {R : Type} [CommRing R]

/-- A term is its coefficient and its frequency. Repetition is allowed. -/
def wave : List (R × R) → Nat → R
  | [], _ => 0
  | (c,x) :: ps, n => c*x^n + wave ps n

private def differences (a : R) (xs : List (R×R)) : List (R×R) :=
  xs.map (fun (c,x) => (c*(x-a),x))

private theorem step (a : R) (xs : List (R×R)) (n : Nat) :
    wave (differences a xs) n + a * wave xs n = wave xs (n+1) := by
  induction xs with
  | nil => simp only [differences, List.map_nil, wave, Semiring.mul_zero, Semiring.add_zero]
  | cons pair xs ih =>
    obtain ⟨c,x⟩ := pair
    change c*(x-a)*x^n + wave (differences a xs) n + a*(c*x^n + wave xs n) =
      c*x^(n+1) + wave xs (n+1)
    rw [Semiring.pow_succ, ← ih]
    grind

private theorem peel (a c : R) (xs : List (R×R)) (n : Nat) :
    wave (differences a xs) n + a*wave ((c,a)::xs) n = wave ((c,a)::xs) (n+1) := by
  change wave (differences a xs) n + a*(c*a^n + wave xs n) =
    c*a^(n+1) + wave xs (n+1)
  rw [Semiring.pow_succ, ← step a xs n]
  grind

/-- A sum of m geometric sequences which is zero on the first m indices
vanishes on every natural index. No cancellation or distinctness criterion
on the frequencies is needed. -/
theorem wave_vanishes (xs : List (R×R)) (n : Nat) (len : xs.length = n)
    (start : Nat) (zeros : ∀ i < n, wave xs (start+i) = 0) :
    ∀ j, wave xs (start+j) = 0 := by
  induction n generalizing xs with
  | zero =>
    have e := List.length_eq_zero_iff.mp len
    simp [e,wave]
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons pair xs =>
      obtain ⟨c,a⟩ := pair
      have l : (differences a xs).length = n := by simpa [differences] using len
      have init (i : Nat) (hi : i < n) : wave (differences a xs) (start+i) = 0 := by
        have recurrence := peel a c xs (start+i)
        rw [zeros i (by omega), Semiring.mul_zero, Semiring.add_zero] at recurrence
        exact recurrence.trans (zeros (i+1) (by omega))
      have all := ih (differences a xs) l init
      intro j
      induction j with
      | zero => exact zeros 0 (Nat.zero_lt_succ n)
      | succ j prior =>
        have recurrence := peel a c xs (start+j)
        rw [all j, prior, Semiring.mul_zero, Semiring.add_zero] at recurrence
        exact recurrence.symm

#print axioms wave_vanishes

end A154258.SparseOrbit
