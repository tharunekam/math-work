prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Omega
import Init.TacticsExtra

namespace W9061561.DigitNorm

/-- Decimal digits are listed from units upward; the distinguished first digit
retains the distinction between a one-digit input and a zero at the upper edge. -/
def value (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => a + 10 * value b bs

def difference (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => (a-b) + (b-a) + 10 * difference b bs

def leadingPlace (a : Nat) : List Nat → Nat
  | [] => 10 * a
  | b :: bs => 10 * leadingPlace b bs

def overlap (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => min a b + 10 * overlap b bs

private theorem edge_identity (a b : Nat) :
    (a-b)+(b-a)+2*min a b = a+b := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

/-- The exact identity includes every possible pair of adjacent nonzero digits. -/
theorem decimal_identity (a : Nat) (ds : List Nat) :
    10 * difference a ds + a + leadingPlace a ds + 20 * overlap a ds = 11 * value a ds := by
  induction ds generalizing a with
  | nil => simp only [difference, value, leadingPlace, overlap]; omega
  | cons b bs ih =>
    simp only [difference, value, leadingPlace, overlap]
    have h := ih b
    have he := edge_identity a b
    omega

/-- If two odd squares are the centered input and output at a genuine
triangular pair, their Pell-type norm is fixed by the endpoints and overlap. -/
theorem centered_identity (a : Nat) (ds : List Nat) (u v : Nat)
    (hu : u*u=8*value a ds+1) (hv : v*v=8*difference a ds+1) :
    11*(u*u)=10*(v*v)+1+8*a+8*leadingPlace a ds+160*overlap a ds := by
  have h := decimal_identity a ds
  omega

end W9061561.DigitNorm
