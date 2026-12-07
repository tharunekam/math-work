module
prelude
public import QuartetCore
public import Init.Data.Int.Lemmas
@[expose] public section

namespace SunA154258.ConsecutiveShifts
open SunA154258.HardRectangle SunA154258.QuartetCore

def fibZ (k : Nat) : Int := (fastFib k : Int)

def sign : Nat → Int
  | 0 => 1
  | n + 1 => -sign n

theorem fibZ_step (n : Nat) : fibZ (n+2) = fibZ n + fibZ (n+1) := by
  unfold fibZ
  rw [fstep, Int.natCast_add]

private theorem cassini_step (a b : Int) :
    b*b + b*(a+b) - (a+b)*(a+b) = -(a*a + a*b - b*b) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm b a]
  omega

theorem cassini (n : Nat) :
    fibZ n * fibZ n + fibZ n * fibZ (n+1) - fibZ (n+1)*fibZ (n+1) = sign (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change fibZ (n+1)*fibZ (n+1) + fibZ (n+1)*fibZ (n+2) - fibZ (n+2)*fibZ (n+2) = -sign (n+1)
    rw [fibZ_step, cassini_step, ih]

theorem double_odd (n : Nat) :
    fibZ (2*n+1) = fibZ n * fibZ n + fibZ (n+1)*fibZ (n+1) := by
  have h := (sum_pair n n).1
  rw [show n+n+1 = 2*n+1 by omega] at h
  unfold fibZ
  rw [h, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]

theorem square_columns (n : Nat) :
    fibZ (2*n+1) + fibZ (2*n+3) = 5 * (fibZ (n+1)*fibZ (n+1)) + 2*sign (n+1) := by
  rw [show 2*n+3 = 2*(n+1)+1 by omega, double_odd n, double_odd (n+1), ← cassini n]
  change _ + (fibZ (n+1)*fibZ (n+1) + fibZ (n+2)*fibZ (n+2)) = _
  rw [fibZ_step]
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm (fibZ (n+1)) (fibZ n)]
  omega

theorem sign_parity (n : Nat) : sign n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change -sign n = _
    rw [ih]
    split <;> split <;> omega

theorem shift_value (u v c x y : Int) :
    u*(x+y) + v*x + c*x = (u+v+c)*x + u*y := by
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem prune_high (u v e : Int) (hu : 17 ≤ u) (hv : 17 ≤ v) (he : -6 ≤ e) :
    17 ≤ u+v+e ∧ 17 ≤ u := by omega

theorem prune_low (u v e : Int) (hu : u ≤ -17) (hv : v ≤ -17) (he : e ≤ 5) :
    u+v+e ≤ -17 ∧ u ≤ -17 := by omega

theorem pruned_endpoint (u v correction j : Int)
    (h : (17 ≤ u ∧ 17 ≤ v) ∨ (u ≤ -17 ∧ v ≤ -17))
    (hc : -2 ≤ correction ∧ correction ≤ 2) (hj : 0 ≤ j ∧ j ≤ 6) :
    u+v+correction ≠ -5*j := by omega

#print axioms square_columns
#print axioms sign_parity
#print axioms pruned_endpoint
end SunA154258.ConsecutiveShifts
