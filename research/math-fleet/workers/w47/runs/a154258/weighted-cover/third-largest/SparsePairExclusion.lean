prelude
import SparseOrbit

open Lean.Grind

namespace A154258.SparseOrbit

variable {R : Type} [CommRing R]

/-- A finite univariate factor represents the two allowed zero values of
a common cyclic character. -/
structure PairFactor (R : Type) where
  frequency : R
  first : R
  second : R

def PairFactor.value (f : PairFactor R) (n : Nat) : R :=
  (f.frequency^n - f.first)*(f.frequency^n - f.second)

private def quadratic (f : PairFactor R) : List (R×R) :=
  [(f.first*f.second,1), (-(f.first+f.second),f.frequency), (1,f.frequency*f.frequency)]

private theorem quadratic_value (f : PairFactor R) (n : Nat) :
    wave (quadratic f) n = f.value n := by
  simp only [quadratic, wave, Semiring.one_pow, Semiring.mul_one, CommSemiring.mul_pow,
    Semiring.one_mul, Semiring.add_zero, PairFactor.value]
  grind

private theorem append_wave (xs ys : List (R×R)) (n : Nat) :
    wave (xs++ys) n = wave xs n + wave ys n := by
  induction xs with
  | nil => change wave ys n = 0 + wave ys n; grind
  | cons e xs ih =>
    obtain ⟨c,r⟩ := e
    change c*r^n + wave (xs++ys) n = (c*r^n + wave xs n) + wave ys n
    rw [ih,Semiring.add_assoc]

private def timesTerm (c a : R) (xs : List (R×R)) : List (R×R) :=
  xs.map (fun (d,b) => (c*d,a*b))

private theorem timesTerm_value (c a : R) (xs : List (R×R)) (n : Nat) :
    wave (timesTerm c a xs) n = (c*a^n)*wave xs n := by
  induction xs with
  | nil => change 0=(c*a^n)*0; rw [Semiring.mul_zero]
  | cons e xs ih =>
    obtain ⟨d,b⟩ := e
    change (c*d)*(a*b)^n + wave (timesTerm c a xs) n = (c*a^n)*(d*b^n + wave xs n)
    rw [ih,CommSemiring.mul_pow]
    grind

private def times : List (R×R) → List (R×R) → List (R×R)
  | [], _ => []
  | (c,r)::xs, ys => timesTerm c r ys ++ times xs ys

private theorem times_length (xs ys : List (R×R)) :
    (times xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [times]
  | cons e xs ih =>
    obtain ⟨c,r⟩ := e
    simp only [times, timesTerm, List.length_append, List.length_map, List.length_cons, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem times_value (xs ys : List (R×R)) (n : Nat) :
    wave (times xs ys) n = wave xs n * wave ys n := by
  induction xs with
  | nil => change 0=0*_; rw [Semiring.zero_mul]
  | cons e xs ih =>
    obtain ⟨c,r⟩ := e
    change wave (timesTerm c r ys ++ times xs ys) n =
      (c*r^n + wave xs n) * wave ys n
    rw [append_wave,timesTerm_value,ih,Semiring.right_distrib]

def evaluatePairs : List (PairFactor R) → Nat → R
  | [], _ => 1
  | p::ps, n => p.value n * evaluatePairs ps n

private def expandPairs : List (PairFactor R) → List (R×R)
  | [] => [(1,1)]
  | p::ps => times (quadratic p) (expandPairs ps)

private theorem expand_length (xs : List (PairFactor R)) :
    (expandPairs xs).length = 3^xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change (times (quadratic p) (expandPairs ps)).length = 3^(ps.length+1)
    rw [times_length,ih,Nat.pow_succ]
    exact Nat.mul_comm 3 _

private theorem expand_value (xs : List (PairFactor R)) (n : Nat) :
    wave (expandPairs xs) n = evaluatePairs xs n := by
  induction xs with
  | nil => simp only [expandPairs,evaluatePairs,wave,Semiring.one_pow,Semiring.mul_one,Semiring.add_zero]
  | cons p ps ih =>
    change wave (times (quadratic p) (expandPairs ps)) n = p.value n * evaluatePairs ps n
    rw [times_value,quadratic_value,ih]

/-- With k pairs of forbidden values in cyclic characters, vanishing on 3^k
consecutive indices forces vanishing at every subsequent index. -/
theorem grouped_interval (xs : List (PairFactor R)) (start : Nat)
    (zeros : ∀ i < 3^xs.length, evaluatePairs xs (start+i) = 0) :
    ∀ j, evaluatePairs xs (start+j) = 0 := by
  intro j
  rw [← expand_value]
  apply wave_vanishes (expandPairs xs) (3^xs.length) (expand_length xs) start _ j
  intro i hi
  rw [expand_value]
  exact zeros i hi

#print axioms grouped_interval

end A154258.SparseOrbit
