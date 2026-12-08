import Init

namespace LucasStageTwoIdentity

open Lean.Grind

variable {R : Type u} [CommRing R]

/-- The two powers of an invertible element and its inverse. -/
def powerTrace (x y : R) (n : Nat) : R := x^n + y^n

/-- Lucas traces with unit determinant, specified by their defining recurrence. -/
def lucas (p : R) : Nat → R
  | 0 => 2
  | 1 => p
  | n+2 => p * lucas p (n+1) - lucas p n

/-- Write a,b for the powers at m-j and c,d for the powers at j.
This identity only uses the two inverse relations. -/
theorem norm_one_identity (a b c d : R) (ab : a*b=1) (cd : c*d=1) :
    (a*c + b*d - (c+d))^2 = (a*c^2 + b*d^2 - 2) * (a+b-2) := by
  grind

private theorem next_trace {x y : R} (h : x*y=1) (n : Nat) :
    powerTrace x y (n+2) = (x+y)*powerTrace x y (n+1)-powerTrace x y n := by
  simp only [powerTrace, Semiring.pow_succ]
  grind

/-- The recurrence computes x^n+y^n whenever x and y are mutual inverses. -/
theorem lucas_eq_powerTrace {x y : R} (h : x*y=1) : (n : Nat) →
    lucas (x+y) n = powerTrace x y n
  | 0 => by simp only [lucas, powerTrace, Semiring.pow_zero]; grind
  | 1 => by simp only [lucas, powerTrace, Semiring.pow_one]
  | n+2 => by rw [lucas, lucas_eq_powerTrace h (n+1), lucas_eq_powerTrace h n, next_trace h]

/-- The Lucas product formula, proved from the recurrence over any commutative ring. -/
theorem trace_product (p : R) : (j k : Nat) →
    lucas p (k+j)*lucas p j = lucas p (k+2*j) + lucas p k
  | 0, k => by simp only [Nat.add_zero, Nat.mul_zero, lucas]; grind
  | 1, k => by
    have recStep : lucas p (k+2) = p*lucas p (k+1) - lucas p k := rfl
    change lucas p (k+1)*p = lucas p (k+2) + lucas p k
    grind
  | j+2, k => by
    have first := trace_product p (j+1) (k+1)
    have second := trace_product p j (k+2)
    rw [show k+1+(j+1) = k+(j+2) by omega,
      show k+1+2*(j+1) = k+2*j+3 by omega] at first
    rw [show k+2+j = k+(j+2) by omega,
      show k+2+2*j = k+2*j+2 by omega] at second
    have recHigh : lucas p (k+2*j+4) = p*lucas p (k+2*j+3) - lucas p (k+2*j+2) := rfl
    have recLow : lucas p (k+2) = p*lucas p (k+1) - lucas p k := rfl
    have recBaby : lucas p (j+2) = p*lucas p (j+1) - lucas p j := rfl
    rw [show k+2*(j+2) = k+2*j+4 by omega, recBaby]
    grind

/-- Composing two Lucas evaluations gives the giant step at the product index. -/
theorem stride (p : R) (w : Nat) : (k : Nat) → lucas (lucas p w) k = lucas p (w*k)
  | 0 => by simp only [Nat.mul_zero, lucas]
  | 1 => by simp only [Nat.mul_one, lucas]
  | k+2 => by
    have combine := trace_product p w (w*k)
    rw [← Nat.mul_succ w k, show w*k+2*w = w*(k+2) by rw [Nat.mul_add, Nat.mul_comm w 2]] at combine
    rw [lucas, stride p w (k+1), stride p w k]
    grind

/-- Williams stage II, including j=0 and m=j. No splitting field is needed. -/
theorem lucas_stage_two (p : R) {m j : Nat} (le : j ≤ m) :
    (lucas p m - lucas p j)^2 =
      (lucas p (m+j) - 2) * (lucas p (m-j) - 2) := by
  have sum := trace_product p j (m-j)
  rw [Nat.sub_add_cancel le, show m-j+2*j = m+j by omega] at sum
  have product := trace_product p (m-j) (2*j)
  rw [show 2*j+(m-j) = m+j by omega, show 2*j+2*(m-j) = 2*m by omega] at product
  have squareM := trace_product p m 0
  have squareJ := trace_product p j 0
  simp only [Nat.zero_add, lucas] at squareM squareJ
  grind

/-- The exact difference formed by a stride-w giant step and baby step j. -/
theorem giant_baby (p : R) (w k j : Nat) (le : j ≤ w*k) :
    (lucas (lucas p w) k - lucas p j)^2 =
      (lucas p (w*k+j)-2)*(lucas p (w*k-j)-2) := by
  rw [stride]
  exact lucas_stage_two p le

/-- Trace formulation for a norm-one element and its inverse. -/
theorem power_trace_stage_two {x y : R} (h : x*y=1) {m j : Nat} (le : j ≤ m) :
    (powerTrace x y m - powerTrace x y j)^2 =
      (powerTrace x y (m+j) - 2) * (powerTrace x y (m-j) - 2) := by
  simpa only [lucas_eq_powerTrace h] using lucas_stage_two (x+y) le

end LucasStageTwoIdentity
