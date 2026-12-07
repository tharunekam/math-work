prelude
import EvenGap
import ChainGeometry

namespace A087597.DecimalEvenGap
open A087597.BarePrefix
open A087597.ChainGeometry
open A087597.EvenGap

/-- Appending an exactly prescribed number of decimal digits, allowing
initial zeros in that suffix, amounts to testing this half-open interval. -/
def triangleExtension (n q : Nat) : Prop := Exists (fun m : Nat =>
  q*q*triangle n ≤ triangle m ∧ triangle m < q*q*triangle n+q*q)

private theorem width_double (r : Nat) : 2*((r+r)*(r+r)) = 8*(r*r) := by
  have square : (r+r)*(r+r) = (2*2)*(r*r) := by
    rw [← Nat.two_mul r]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [square, ← Nat.mul_assoc]

/-- A triangular prefix T(n) admits an extension after appending 2s digits
exactly when 2n+1 < 7*(10^s/2), setting 2r=10^s in this theorem. -/
theorem triangular_extension_iff (n r : Nat) (hr : 0<r) :
    triangleExtension n (r+r) ↔ n+n+1 < 7*r := by
  let q := r+r
  have lower : 2*(q*q*triangle n) = base n r := by
    change 2*(q*q*triangle n) = q*q*(n*(n+1))
    rw [product_eq_double_triangle n, Nat.mul_left_comm 2 (q*q)]
  have upper : 2*(q*q*triangle n+q*q) = base n r + 8*(r*r) := by
    rw [Nat.mul_add, lower]
    exact congrArg (fun v => base n r + v) (width_double r)
  constructor
  case mp =>
    intro sol
    cases sol with
    | intro m hm =>
      have low := Nat.mul_le_mul_left 2 hm.1
      have high := Nat.mul_lt_mul_of_pos_left hm.2 (show 0<2 by decide)
      rw [lower, ← product_eq_double_triangle m] at low
      rw [upper, ← product_eq_double_triangle m] at high
      exact (exact_gap n r hr).mp ⟨m, low, high⟩
  case mpr =>
    intro yes
    cases (exact_gap n r hr).mpr yes with
    | intro m hm =>
      have low := hm.1
      have high := hm.2
      rw [← lower, product_eq_double_triangle m] at low
      rw [← upper, product_eq_double_triangle m] at high
      have short : triangle m < q*q*triangle n+q*q := by
        cases Nat.lt_or_ge (triangle m) (q*q*triangle n+q*q) with
        | inl h => exact h
        | inr h => exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 h)) high)
      exact ⟨m, Nat.le_of_mul_le_mul_left low (show 0<2 by decide), short⟩

#print axioms triangular_extension_iff
end A087597.DecimalEvenGap

