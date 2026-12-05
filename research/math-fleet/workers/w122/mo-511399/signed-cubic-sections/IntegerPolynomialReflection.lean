import Mathlib

namespace SadowskiPolynomial

def value (x : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: p => (a : ℚ) + x * value x p

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b :: p => (a * b) :: scale a p

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

theorem value_add (x : ℚ) (p q : List ℤ) :
    value x (add p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [add, value]
  | cons a p ih =>
    cases q with
    | nil => simp [add, value]
    | cons b q =>
      simp only [add, value, Int.cast_add, ih]
      ring

theorem value_scale (x : ℚ) (a : ℤ) (p : List ℤ) :
    value x (scale a p) = (a : ℚ) * value x p := by
  induction p with
  | nil => simp [scale, value]
  | cons b p ih =>
    simp only [scale, value, Int.cast_mul, ih]
    ring

theorem value_mul (x : ℚ) (p q : List ℤ) :
    value x (mul p q) = value x p * value x q := by
  induction p with
  | nil => simp [mul, value]
  | cons a p ih =>
    simp only [mul, value_add, value_scale, value, Int.cast_zero, zero_add, ih]
    ring

def zeros : List ℤ → Bool
  | [] => true
  | a :: p => decide (a = 0) && zeros p

theorem value_of_zeros (x : ℚ) (p : List ℤ) (hz : zeros p = true) :
    value x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have pair : a = 0 ∧ zeros p = true := by simpa [zeros] using hz
    simp [value, pair.1, ih pair.2]

inductive Formula where
  | data (p : List ℤ)
  | plus (f g : Formula)
  | minus (f g : Formula)
  | times (f g : Formula)

namespace Formula

def coefficients : Formula → List ℤ
  | .data p => p
  | .plus f g => add f.coefficients g.coefficients
  | .minus f g => add f.coefficients (scale (-1) g.coefficients)
  | .times f g => mul f.coefficients g.coefficients

def eval (x : ℚ) : Formula → ℚ
  | .data p => value x p
  | .plus f g => f.eval x + g.eval x
  | .minus f g => f.eval x - g.eval x
  | .times f g => f.eval x * g.eval x

theorem sound (x : ℚ) (f : Formula) : value x f.coefficients = f.eval x := by
  induction f with
  | data p => rfl
  | plus f g ih jh => simp only [coefficients, value_add, ih, jh, eval]
  | times f g ih jh => simp only [coefficients, value_mul, ih, jh, eval]
  | minus f g ih jh =>
    simp only [coefficients, value_add, value_scale, ih, jh, eval, Int.cast_neg, Int.cast_one]
    ring

theorem certificate (f g : Formula) (closed : zeros (f.minus g).coefficients = true)
    (x : ℚ) : f.eval x = g.eval x := by
  have h := value_of_zeros x _ closed
  rw [sound] at h
  exact sub_eq_zero.mp h

end Formula
end SadowskiPolynomial
