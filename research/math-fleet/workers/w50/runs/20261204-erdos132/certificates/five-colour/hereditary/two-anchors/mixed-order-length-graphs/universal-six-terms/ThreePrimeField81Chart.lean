import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement
import ThreePrimeBalance

namespace Erdos132.ThreePrimeBalance
variable {K : Type*} [Field K]

/-- Evaluate base-three coefficients at a chosen primitive fifth root in the residue field. -/
def encoded (x : K) (c : Nat) : K :=
  (digit c 0 : K) + (digit c 1 : K)*x + (digit c 2 : K)*x^2 + (digit c 3 : K)*x^3

def value (x : K) (e : Nat) : K := encoded x (code e)

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem actual_power_transition (x : K) (three : (3 : K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (i : Fin 80) :
    (2+x)*value x i.val = value x ((i.val+1)%80) := by
  fin_cases i
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(-1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(2)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(-1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(2)*x+(2)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(2)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(-1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1))*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)+(1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)+(-1)*x+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(2)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)+(2)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+(0)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (0)*fifth+((1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)*x+(1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (2)*fifth+((-1)+(1)*x^2+(1)*x^3)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, digit] <;> linear_combination (1)*fifth+((1)*x^2+(1)*x^3)*three

theorem actual_subtract_from_one (x : K) (three : (3 : K)=0) (i : Fin 80) :
    1-value x i.val = value x (residueLog i.val) := by
  fin_cases i
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination (0)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1))*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)+(-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x+(-1)*x^2+(-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^3)*three
  · norm_num [value, encoded, code, powers, residueLog, differences, digit] <;> linear_combination ((-1)*x^2+(-1)*x^3)*three

theorem actual_powers (x : K) (three : (3 : K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (n : Nat) (hn : n<80) :
    (2+x)^n = value x n := by
  induction n with
  | zero => norm_num [value, encoded, code, powers, digit]
  | succ n ih =>
    have h := actual_power_transition x three fifth ⟨n, by omega⟩
    change (2+x)*value x n = value x ((n+1)%80) at h
    rw [Nat.mod_eq_of_lt hn] at h
    rw [pow_succ, ih (by omega), mul_comm]
    exact h

theorem actual_order (x : K) (three : (3 : K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (different : x≠1) :
    orderOf (2+x) = 80 := by
  have endStep := actual_power_transition x three fifth (79 : Fin 80)
  have p79 := actual_powers x three fifth 79 (by decide)
  have pow80 : (2+x)^80=1 := by
    rw [show (80:Nat)=79+1 by decide, pow_succ, p79, mul_comm]
    convert endStep using 1 <;> norm_num [value, encoded, code, powers, digit]
  have p40 := actual_powers x three fifth 40 (by decide)
  norm_num [value, encoded, code, powers, digit] at p40
  have p16 := actual_powers x three fifth 16 (by decide)
  norm_num [value, encoded, code, powers, digit] at p16
  have fifthRoot : x^5=1 := by linear_combination (x-1)*fifth
  have p3 : x^3 ≠ 1 := by
    intro h
    apply different
    linear_combination (x^3+1)*h-x*fifthRoot
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) pow80
  intro p prime divides
  have bound : p<81 := by have := Nat.le_of_dvd (by decide : 0<80) divides; omega
  have census : ∀ i : Fin 81, Nat.Prime i.val → i.val ∣ 80 → i.val=2 ∨ i.val=5 := by decide +kernel
  rcases census ⟨p,bound⟩ prime divides with hp | hp
  · subst p
    change (2+x)^40 ≠ 1
    rw [p40]
    intro h
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination h
  · subst p
    change (2+x)^16 ≠ 1
    rw [p16]
    exact p3

theorem actual_minus_fifth (x : K) (three : (3 : K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) : (2+x)^72 = -x := by
  have h := actual_powers x three fifth 72 (by decide)
  norm_num [value, encoded, code, powers, digit] at h
  linear_combination h+x*three

#print axioms actual_power_transition
#print axioms actual_subtract_from_one
#print axioms actual_powers
#print axioms actual_order
#print axioms actual_minus_fifth
end Erdos132.ThreePrimeBalance
