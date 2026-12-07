module
prelude
public import Init.Omega
public import Init.Data.Array.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.ByCases

@[expose] public section
namespace SunA154258.FiniteUpper

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | k+1 => let prev := pair k; (prev.2, prev.1+prev.2)

def value (k : Nat) : Nat := (pair k).1

theorem step (k : Nat) : value (k+2) = value k + value (k+1) := rfl

theorem monotone {i j : Nat} (le : i ≤ j) : value i ≤ value j := by
  have adjacent (k : Nat) : value k ≤ value (k+1) := by
    cases k with
    | zero => decide
    | succ k =>
      change value (k+1) ≤ value (k+2)
      rw [step]
      omega
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (adjacent _)

theorem agrees (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (k : Nat) : f k = value k := by
  have pairwise (i : Nat) : f i = value i ∧ f (i+1) = value (i+1) := by
    induction i with
    | zero => exact ⟨z,o⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      change f (i+2) = value (i+2)
      rw [rec, step, ih.1, ih.2]
  exact (pairwise k).1

def check (n floor columns : Nat) (divisors : Array Nat) (i j : Nat) : Bool :=
  let p := n - value i - (value j)^2
  let d := divisors[i * columns + j]?.getD 0
  decide (2 ≤ i → 2 ≤ j → (value i % 2=1 ∨ value j % 2=1) → floor < p → p%2=1 →
    1<d ∧ d<p ∧ p%d=0)

/-- A finite grid of explicit divisors gives a universal upper bound on the prime summand. -/
theorem bound_of_table (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (n floor rows columns : Nat) (table : Array Nat)
    (row_bound : n-floor < value rows) (col_bound : n-floor < value columns * value columns)
    (valid : ∀ i : Fin rows, ∀ j : Fin columns, check n floor columns table i.val j.val = true)
    (p i j : Nat) (hi : 1<i) (hj : 1<j) (hp : p%2=1)
    (eligible : f i%2=1 ∨ f j%2=1) (eq : p + f i + (f j)^2 = n)
    (prime : ∀ d, 1<d → d<p → p%d≠0) : p≤floor := by
  rw [agrees f z o rec i, agrees f z o rec j] at eligible eq
  by_cases large : floor < p
  · have ib : i < rows := by
      by_cases h : rows ≤ i
      · have m := monotone h
        omega
      · omega
    have jb : j < columns := by
      by_cases h : columns ≤ j
      · have m := Nat.mul_le_mul (monotone h) (monotone h)
        rw [Nat.pow_two] at eq
        omega
      · omega
    have test := valid ⟨i,ib⟩ ⟨j,jb⟩
    simp only [check, decide_eq_true_eq] at test
    have diff : n - value i - (value j)^2 = p := by omega
    rw [diff] at test
    have witness := test hi hj eligible large hp
    exact False.elim ((prime _ witness.1 witness.2.1) witness.2.2)
  · omega

#print axioms bound_of_table
end SunA154258.FiniteUpper
