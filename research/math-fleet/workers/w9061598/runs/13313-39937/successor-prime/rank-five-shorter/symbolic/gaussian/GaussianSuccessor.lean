import Mathlib
import FixedSourceFrobenius

namespace E1052.GaussianSuccessor

/-- A Frobenius-swapped quotient has norm one at any multiple of the successor. -/
theorem quotient_pow_eq_one {F : Type*} [Field F] {a b : F} {q E : ℕ}
    (hb : b ≠ 0) (hab : a^q = b) (hba : b^q = a) (hE : q+1 ∣ E) :
    (a/b)^E = 1 := by
  rw [div_pow, E1052.FixedSourceFrobenius.swapped_powers hab hba hE]
  exact div_self (pow_ne_zero E hb)

/-- The rational trace attached to a square root of minus one. -/
theorem gaussian_trace {F : Type*} [Field F] {u i : F}
    (hi : i^2 = -1) (hden : u^2+1 ≠ 0) :
    (u+i)/(u-i) + (u-i)/(u+i) = 2*(u^2-1)/(u^2+1) := by
  have hp : (u+i)*(u-i) = u^2+1 := by
    calc
      (u+i)*(u-i) = u^2-i^2 := by ring
      _ = u^2+1 := by rw [hi]; ring
  have hn : (u+i)^2+(u-i)^2 = 2*(u^2-1) := by
    calc
      (u+i)^2+(u-i)^2 = 2*(u^2+i^2) := by ring
      _ = 2*(u^2-1) := by rw [hi]; ring
  have hprod : (u+i)*(u-i) ≠ 0 := by rw [hp]; exact hden
  have ha : u+i ≠ 0 := by intro h; apply hprod; rw [h, zero_mul]
  have hb : u-i ≠ 0 := by intro h; apply hprod; rw [h, mul_zero]
  calc
    (u+i)/(u-i) + (u-i)/(u+i)
        = ((u+i)^2+(u-i)^2)/((u+i)*(u-i)) := by field_simp [ha,hb]; ring
    _ = 2*(u^2-1)/(u^2+1) := by rw [hn, hp]

/-- The scalar trace obstruction once Frobenius interchanges the conjugates. -/
theorem successor_trace {F : Type*} [Field F] {a b : F} {q E : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a^q=b) (hba : b^q=a) (hE : q+1 ∣ E) :
    (a/b)^E+(b/a)^E = 2 := by
  rw [quotient_pow_eq_one hb hab hba hE, quotient_pow_eq_one ha hba hab hE]
  ring

end E1052.GaussianSuccessor
