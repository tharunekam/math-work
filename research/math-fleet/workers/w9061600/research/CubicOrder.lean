import Mathlib

/-! Integral cubic order in the basis 1, t, t² with t³ = 18 − 3t. -/

namespace Mordell82

@[ext] structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

namespace Cubic

def product (x y : Cubic) : Cubic :=
  ⟨x.a * y.a + 18 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) + 18 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c⟩

instance : Mul Cubic := ⟨product⟩
instance : One Cubic := ⟨⟨1, 0, 0⟩⟩

@[simp] theorem mul_a (x y : Cubic) :
    (x * y).a = x.a * y.a + 18 * (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : Cubic) :
    (x * y).b = x.a * y.b + x.b * y.a - 3 * (x.b * y.c + x.c * y.b) +
      18 * x.c * y.c := rfl
@[simp] theorem mul_c (x y : Cubic) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - 3 * x.c * y.c := rfl
@[simp] theorem one_a : (1 : Cubic).a = 1 := rfl
@[simp] theorem one_b : (1 : Cubic).b = 0 := rfl
@[simp] theorem one_c : (1 : Cubic).c = 0 := rfl

instance : CommMonoid Cubic where
  one := 1
  mul := (· * ·)
  mul_assoc x y z := by apply Cubic.ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  mul_comm x y := by apply Cubic.ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  one_mul x := by apply Cubic.ext <;> simp
  mul_one x := by apply Cubic.ext <;> simp

def norm (x : Cubic) : ℤ :=
  x.a ^ 3 - 6 * x.a ^ 2 * x.c + 3 * x.a * x.b ^ 2 - 54 * x.a * x.b * x.c +
    9 * x.a * x.c ^ 2 + 18 * x.b ^ 3 + 54 * x.b * x.c ^ 2 + 324 * x.c ^ 3

@[simp] theorem norm_one : norm 1 = 1 := by decide

theorem norm_mul (x y : Cubic) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]
  ring

def unitSmall : Cubic := ⟨-71, 7, 11⟩
def unitLarge : Cubic := ⟨9577, 2675, 1193⟩

theorem units_inverse : unitSmall * unitLarge = 1 := by decide
theorem unitSmall_norm : norm unitSmall = 1 := by decide
theorem unitLarge_norm : norm unitLarge = 1 := by decide

theorem linear_norm (u v : ℤ) :
    norm ⟨u, -v, 0⟩ = u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 := by
  simp only [norm]
  ring

/-- Integration of the archimedean unit classification and the finite/29-adic lift. -/
theorem thue_unique_of_unit_certificates
    (hclass : ∀ z : Cubic, norm z = 1 → ∃ n : ℕ, z = unitSmall ^ n ∨ z = unitLarge ^ n)
    (hsmall : ∀ n : ℕ, (unitSmall ^ n).c = 0 → n = 0)
    (hlarge : ∀ n : ℕ, (unitLarge ^ n).c = 0 → n = 0)
    (u v : ℤ) (h : u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 = 1) : u = 1 ∧ v = 0 := by
  obtain ⟨n, he | he⟩ := hclass ⟨u, -v, 0⟩ ((linear_norm u v).trans h)
  · have hn := hsmall n (by rw [← he])
    subst n
    rw [pow_zero] at he
    have ha := congrArg Cubic.a he
    have hb := congrArg Cubic.b he
    change u = 1 at ha
    change -v = 0 at hb
    exact ⟨ha, by omega⟩
  · have hn := hlarge n (by rw [← he])
    subst n
    rw [pow_zero] at he
    have ha := congrArg Cubic.a he
    have hb := congrArg Cubic.b he
    change u = 1 at ha
    change -v = 0 at hb
    exact ⟨ha, by omega⟩

end Cubic
end Mordell82
