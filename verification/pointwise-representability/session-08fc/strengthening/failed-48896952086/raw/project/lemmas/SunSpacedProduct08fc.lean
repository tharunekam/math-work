import Init

/-!
# Products of distinct natural numbers in one residue class

Session sess-20261211-2258-08fc. This is the ordered arithmetic component
of a62e's exclusive-prime obstruction argument. It does not assert that
the required exclusive primes have already been selected from Sun's rows.
-/

namespace SunSpacedProduct08fc

/-- Product of `count` terms beginning at `start`, with difference `step`. -/
def progressionProduct (start step count : Nat) : Nat :=
  match count with
  | 0 => 1
  | k + 1 => start * progressionProduct (start + step) step k

/-- Positive initial terms give a positive progression product. -/
theorem progression_pos {start : Nat} (step count : Nat) (hs : 0 < start) :
    0 < progressionProduct start step count := by
  induction count generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos hs (ih (by omega))

/-- Adding positive progression terms cannot decrease the product. -/
theorem progression_mono_count {start step m n : Nat} (hs : 0 < start)
    (hmn : m ≤ n) : progressionProduct start step m ≤ progressionProduct start step n := by
  induction n generalizing start m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    cases m with
    | zero => exact progression_pos step (n + 1) hs
    | succ m =>
      exact Nat.mul_le_mul_left start (ih (by omega) (by omega))

/-- A list with the indicated separation dominates the arithmetic progression. -/
theorem progression_le_prod (xs : List Nat) {start step : Nat}
    (lower : ∀ x ∈ xs, start ≤ x)
    (spaced : xs.Pairwise (fun x y => x + step ≤ y)) :
    progressionProduct start step xs.length ≤ xs.prod := by
  induction xs generalizing start with
  | nil => simp [progressionProduct]
  | cons x xs ih =>
    have hx : start ≤ x := lower x (by simp)
    have pair := List.pairwise_cons.mp spaced
    have tailLower (y : Nat) (hy : y ∈ xs) : start + step ≤ y :=
      Nat.le_trans (Nat.add_le_add_right hx step) (pair.1 y hy)
    change start * progressionProduct (start + step) step xs.length ≤ x * xs.prod
    exact Nat.mul_le_mul hx (ih tailLower pair.2)

/-- Strictly ordered numbers congruent modulo four are at least four apart. -/
theorem gap_four {x y : Nat} (lt : x < y) (same : x % 4 = y % 4) :
    x + 4 ≤ y := by
  omega

/-- The numerical progression for distinct increasing inert primes. Primality
is not needed for this arithmetic implication; the residue and order suffice. -/
theorem inert_progression_le_prod (xs : List Nat)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) :
    progressionProduct 9283 4 xs.length ≤ xs.prod := by
  apply progression_le_prod xs lower
  apply List.Pairwise.imp_of_mem _ ordered
  intro x y hx hy hxy
  exact gap_four hxy ((inert x hx).trans (inert y hy).symm)

/-- Any positive multiple of a sufficiently long ordered list of distinct
inert primes pays the explicit progression product. The selection theorem
supplies primality; this implication needs only its arithmetic data. -/
theorem multiplier_lower_bound (xs : List Nat) {h k : Nat}
    (hh : 0 < h) (count : k ≤ xs.length)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) (divides : xs.prod ∣ h) :
    progressionProduct 9283 4 k ≤ h := by
  exact Nat.le_trans (progression_mono_count (by decide) count)
    (Nat.le_trans (inert_progression_le_prod xs lower inert ordered)
      (Nat.le_of_dvd hh divides))

end SunSpacedProduct08fc
