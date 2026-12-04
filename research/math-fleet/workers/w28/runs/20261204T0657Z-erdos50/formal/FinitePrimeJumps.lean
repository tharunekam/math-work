import Std

namespace MathFleet.W28.FinitePrimeJumps

/-- A finite prefix ratio and its integer multiplicity. The Euler states have
positive denominator and nonnegative weight. -/
structure Prefix where
  numerator : Nat
  denominator : Nat
  weight : Int

/-- Insert a Bernoulli factor with selection probability 1/p using integer weights. -/
def insertFactor (p : Nat) : List Prefix → List Prefix
  | [] => []
  | s :: ss =>
    {s with weight := ((p : Int) - 1) * s.weight} ::
    {numerator := s.numerator * (p - 1), denominator := s.denominator * p,
      weight := s.weight} :: insertFactor p ss

/-- Strict CDF numerator at u/v, computed by cross multiplication. -/
def cdfNumerator (u : Int) (v : Nat) : List Prefix → Int
  | [] => 0
  | s :: ss =>
    (if (s.numerator : Int) * v < u * s.denominator then s.weight else 0) +
      cdfNumerator u v ss

/-- Weight in the interval [a/b,c/d), with the lower endpoint included. -/
def windowNumerator (a : Int) (b : Nat) (c : Int) (d : Nat) : List Prefix → Int
  | [] => 0
  | s :: ss =>
    (if a * s.denominator ≤ (s.numerator : Int) * b ∧
        (s.numerator : Int) * d < c * s.denominator then s.weight else 0) +
      windowNumerator a b c d ss

/-- At x=u/v the strict CDF jumps by the previous weight in [x,xp/(p-1)),
after allowing for the p-fold multiplication of the common denominator. -/
theorem right_jump (u : Int) (v p : Nat) (hp : 2 ≤ p) (xs : List Prefix) :
    cdfNumerator u v (insertFactor p xs) =
      (p : Int) * cdfNumerator u v xs +
        windowNumerator u v (u * p) (v * (p - 1)) xs := by
  induction xs with
  | nil => simp [insertFactor, cdfNumerator, windowNumerator]
  | cons s ss ih =>
    have hsub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    let A : Int := (s.numerator : Int) * v
    let B : Int := u * s.denominator
    have hA : 0 ≤ A := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hP : 0 < (p : Int) := by omega
    have monotone : A < B → A * (p - 1 : Int) < B * p := by
      intro lt
      have hle : A * (p - 1 : Int) ≤ A * p := Int.mul_le_mul_of_nonneg_left (by omega) hA
      exact Int.lt_of_le_of_lt hle (Int.mul_lt_mul_of_pos_right lt hP)
    simp only [insertFactor, cdfNumerator, windowNumerator, Int.natCast_mul, hsub, ih]
    have key₁ : ((s.numerator : Int) * (p - 1) * v < u * (s.denominator * p : Int)) ↔
        A * (p - 1 : Int) < B * p := by dsimp [A,B]; grind
    have key₂ : ((s.numerator : Int) * (v * (p - 1 : Int)) < u * p * s.denominator) ↔
        A * (p - 1 : Int) < B * p := by dsimp [A,B]; grind
    simp only [key₁, key₂]
    change (if A < B then _ else _) + ((if A * (p - 1 : Int) < B * p then _ else _) + _) =
      (p : Int) * ((if A < B then _ else _) + _) +
        ((if B ≤ A ∧ A * (p - 1 : Int) < B * p then _ else _) + _)
    by_cases old : A < B
    · have new := monotone old
      have lower : ¬ B ≤ A := by omega
      simp [old, new, lower]
      grind
    · have lower : B ≤ A := by omega
      by_cases new : A * (p - 1 : Int) < B * p <;> simp [old, lower, new] <;> grind

/-- The jump at x(p-1)/p uses the exact previous window [x(p-1)/p,x). -/
theorem left_jump (u : Int) (v p : Nat) (hp : 2 ≤ p) (xs : List Prefix) :
    cdfNumerator (u * (p - 1 : Nat)) (v * p) (insertFactor p xs) =
      (p : Int) * cdfNumerator (u * (p - 1 : Nat)) (v * p) xs +
        windowNumerator (u * (p - 1 : Nat)) (v * p) u v xs := by
  rw [right_jump _ _ _ hp xs]
  congr 1
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    let C : Int := (p : Int) * (p - 1 : Nat)
    have hC : 0 < C := Int.mul_pos (by omega) (by omega)
    have cancel (a b : Int) : a * C < b * C ↔ a < b := by
      constructor
      · intro h
        by_cases hlt : a < b
        · exact hlt
        · have hge := Int.mul_le_mul_of_nonneg_right (show b ≤ a by omega) (Int.le_of_lt hC)
          omega
      · exact fun h => Int.mul_lt_mul_of_pos_right h hC
    have cut : ((s.numerator : Int) * ((v : Int) * p * (p - 1 : Nat)) <
        u * (p - 1 : Nat) * p * s.denominator) ↔
        (s.numerator : Int) * v < u * s.denominator := by
      have lhs : (s.numerator : Int) * ((v : Int) * p * (p - 1 : Nat)) =
          ((s.numerator : Int) * v) * C := by dsimp [C]; grind
      have rhs : u * (p - 1 : Nat) * p * s.denominator =
          (u * s.denominator) * C := by dsimp [C]; grind
      rw [lhs, rhs]
      exact cancel _ _
    simp only [windowNumerator, Int.natCast_mul, cut, ih]

end MathFleet.W28.FinitePrimeJumps
