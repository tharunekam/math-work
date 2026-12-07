"""Produce a standalone Lean certificate for an exceptional adjacent square window."""
from pathlib import Path
import math

ROOT = 1_732_051
INPUT = ROOT**2 + 974_313
LOW = (ROOT-1)**2
HIGH = ROOT**2
A, B = 36, 20
fib = [0, 1]
for _ in range(40):
    fib.append(sum(fib[-2:]))
assert fib[12] + fib[16]**2 == 974_313 and INPUT-LOW < fib[A] and INPUT-LOW < fib[B]**2
table = []
candidates = set()
for i in range(A):
    row = []
    for j in range(B):
        n = INPUT - fib[i] - fib[j]**2
        d = 0
        if i >= 2 and j >= 2 and LOW < n < HIGH and n%2:
            d = next((x for x in range(3, math.isqrt(n)+1, 2) if n%x == 0), 0)
            assert 1 < d < n and n%d == 0
            candidates.add(n)
        row.append(d)
    table.append(', '.join(map(str,row)))
body = r"""module
prelude
public import Init.Omega
public import Init.Data.Array.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.ByCases

@[expose] public section
namespace SunA154258.SquareWindowObstruction

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def pair : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 => let previous := pair k; (previous.2, previous.1 + previous.2)

private def fib (k : Nat) : Nat := (pair k).1

private theorem step (k : Nat) : fib (k+2) = fib k + fib (k+1) := rfl

private theorem monotone {i j : Nat} (le : i ≤ j) : fib i ≤ fib j := by
  have adjacent (k : Nat) : fib k ≤ fib (k+1) := by
    cases k with
    | zero => decide
    | succ k =>
      change fib (k+1) ≤ fib (k+2)
      rw [step]
      omega
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (adjacent _)

private theorem unique (f : Nat → Nat) (a : f 0 = 0) (b : f 1 = 1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (k : Nat) :
    f k = fib k ∧ f (k+1) = fib (k+1) := by
  induction k with
  | zero => exact ⟨a,b⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change f (k+2) = fib (k+2)
    rw [rec, step, ih.1, ih.2]

private def divisors : Array Nat := #[
    TABLE]

private def checks (i j : Nat) : Bool :=
  let p := INPUT - fib i - (fib j)^2
  let d := divisors[i * BOUNDJ + j]?.getD 0
  decide (2 ≤ i → 2 ≤ j → LOW < p → p < HIGH → p%2 = 1 →
    1 < d ∧ d < p ∧ p%d = 0)

private theorem checked : ∀ i : Fin BOUNDI, ∀ j : Fin BOUNDJ, checks i.val j.val = true := by
  decide +kernel

/-- Every odd summand of the specified Fibonacci shape in the preceding square interval is composite. -/
theorem proper_divisor_in_preceding_interval (f : Nat → Nat) (z : f 0 = 0) (o : f 1 = 1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (p i j : Nat)
    (hi : 1 < i) (hj : 1 < j) (hp : p%2 = 1)
    (lo : (1732051-1)^2 < p) (up : p < 1732051^2)
    (eq : p + f i + (f j)^2 = 1732051^2 + f 12 + (f 16)^2) :
    ∃ d, 1 < d ∧ d < p ∧ p%d = 0 := by
  rw [(unique f z o rec i).1, (unique f z o rec j).1,
    (unique f z o rec 12).1, (unique f z o rec 16).1] at eq
  change p + fib i + (fib j)^2 = INPUT at eq
  change LOW < p at lo
  change p < HIGH at up
  have ib : i < BOUNDI := by
    by_cases h : BOUNDI ≤ i
    · have q := monotone h
      have limit : INPUT - LOW < fib BOUNDI := by decide +kernel
      omega
    · omega
  have jb : j < BOUNDJ := by
    by_cases h : BOUNDJ ≤ j
    · have q := Nat.mul_le_mul (monotone h) (monotone h)
      have limit : INPUT - LOW < fib BOUNDJ * fib BOUNDJ := by decide +kernel
      rw [Nat.pow_two] at eq
      omega
    · omega
  have test := checked ⟨i, ib⟩ ⟨j, jb⟩
  simp only [checks, decide_eq_true_eq] at test
  have value : INPUT - fib i - (fib j)^2 = p := by omega
  rw [value] at test
  exact ⟨_, test hi hj lo up hp⟩

/-- All nontrivial factorizations of the prime square root are excluded. -/
theorem root_irreducible (a b : Nat) (h : a*b = 1732051) : a=1 ∨ b=1 := by
  have small : ∀ d : Fin 1317, 2 ≤ d.val → 1732051 % d.val ≠ 0 := by decide +kernel
  by_cases aa : a < 1317
  · by_cases one : a ≤ 1
    · have az : a ≠ 0 := by intro bad; rw [bad, Nat.zero_mul] at h; contradiction
      exact Or.inl (by omega)
    · have nz := small ⟨a,aa⟩ (show 2≤a by omega)
      exact False.elim (nz (by rw [←h]; exact Nat.mul_mod_right a b))
  · by_cases bb : b < 1317
    · by_cases one : b ≤ 1
      · have bz : b ≠ 0 := by intro bad; rw [bad, Nat.mul_zero] at h; contradiction
        exact Or.inr (by omega)
      · have nz := small ⟨b,bb⟩ (show 2≤b by omega)
        exact False.elim (nz (by rw [←h]; exact Nat.mul_mod_left a b))
    · have bound := Nat.mul_le_mul (show 1317 ≤ a by omega) (show 1317 ≤ b by omega)
      omega

#print axioms proper_divisor_in_preceding_interval
#print axioms root_irreducible
end SunA154258.SquareWindowObstruction
"""
for name,value in [('TABLE',',\n    '.join(table)),('INPUT',str(INPUT)),('LOW',str(LOW)),
                   ('HIGH',str(HIGH)),('BOUNDI',str(A)),('BOUNDJ',str(B))]:
    body=body.replace(name,value)
Path(__file__).with_name('SquareWindowObstruction.lean').write_text(body)
print(len(candidates), 'distinct residuals independently factored')
