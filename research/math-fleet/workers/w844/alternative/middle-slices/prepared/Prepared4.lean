import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
# Reuse sieve data across consecutive W844 segments of the same width

The complementary periodic pattern is the one in @tushargupta-hy's segmented sieve.
The W844 endpoint masks and the special-leaf ordering are unchanged. Each prepared row
contains the values that depend on the prime and the shared width. The starting offset
is supplied only when the segment is evaluated.
-/

namespace W844MiddlePartitions4.Prepared

open H2Seg H2Demo H2MiddleSweep W844MiddleExact

structure PrimeRow where
  prime : ℕ
  quotient : ℕ
  lower : ℕ
  pattern : ℕ
  positive : ℕ
  negative : ℕ

/-- Prepare the two rough masks and the alignment-independent composite mask. -/
def rows (x y S P N : ℕ) : List ℕ → ℕ → List PrimeRow
  | [], _ => []
  | p :: ps, rough =>
    let next := nextR rough y p
    let row : PrimeRow :=
      ⟨p, x / p, y / p + 1, cpat p (depthOf S p) (S + p), P &&& next, N &&& next⟩
    row :: rows x y S P N ps next

/-- Evaluate one segment using the common prime rows. -/
noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2 * A + 1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        (pieceSlices mask row.positive row.quotient row.lower (y + 1) A S : ℤ)
        - pieceSlices mask row.negative row.quotient row.lower (y + 1) A S
        else 0
      let phase := (A + (row.prime + 1) / 2) % row.prime
      part + evaluate y A S rest (mask &&& (row.pattern >>> phase))

theorem evaluate_eq (x y A S P N : ℕ) (ps : List ℕ) (rough mask : ℕ) :
    evaluate y A S (rows x y S P N ps rough) mask =
      fastSweepSlices x y A S P N ps mask rough := by
  induction ps generalizing rough mask with
  | nil => rfl
  | cons p ps ih =>
    let next := nextR rough y p
    let cleared := clr A mask p (depthOf S p) S
    change (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          evaluate y A S (rows x y S P N ps next) cleared) =
      (if Nat.ble (x / p / (2 * A + 1)) p then 0 else
        (if 17 ≤ p then incrementSlices x y p A S mask P N next else 0) +
          fastSweepSlices x y A S P N ps cleared next)
    rw [ih]

/-- All segments in this run share the same prepared data and initial all-ones mask. -/
noncomputable def many (y S : ℕ) (shared : List PrimeRow) (initial : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, A => evaluate y A S shared initial + many y S shared initial n (A + S)

open W844Large4

noncomputable def run (S n A : ℕ) : ℤ :=
  many 31110 S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) n A

theorem run_eq (S n A : ℕ) : run S n A = runL S n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    change evaluate 31110 A S (rows 30110134441897 31110 S PLm NLm MLm RLm) (2 ^ S - 1) +
      run S n (A + S) = blockL A S + runL S n (A + S)
    rw [evaluate_eq, ih]
    rfl

end W844MiddlePartitions4.Prepared

#print axioms W844MiddlePartitions4.Prepared.run_eq
