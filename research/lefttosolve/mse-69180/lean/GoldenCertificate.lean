import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

/-! Exact certificate arithmetic. A pair `(a,b)` denotes `a + b * φ`.
No floating-point or native decision procedure is used in the proofs. -/

namespace PerkelCertificate

structure Golden where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Golden

def zero : Golden := ⟨0, 0⟩
def one : Golden := ⟨1, 0⟩
def add (x y : Golden) : Golden := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Golden) : Golden := ⟨-x.a, -x.b⟩
def sub (x y : Golden) : Golden := add x (neg y)
def mul (x y : Golden) : Golden :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

noncomputable def eval (x : Golden) : ℝ := x.a + x.b * Real.goldenRatio

@[simp] theorem eval_zero : eval zero = 0 := by simp [eval, zero]
@[simp] theorem eval_one : eval one = 1 := by simp [eval, one]
@[simp] theorem eval_add (x y : Golden) : eval (add x y) = eval x + eval y := by
  simp only [eval, add, Int.cast_add]
  ring
@[simp] theorem eval_neg (x : Golden) : eval (neg x) = -eval x := by
  simp only [eval, neg, Int.cast_neg]
  ring
@[simp] theorem eval_sub (x y : Golden) : eval (sub x y) = eval x - eval y := by
  simp [sub, sub_eq_add_neg]
@[simp] theorem eval_mul (x y : Golden) : eval (mul x y) = eval x * eval y := by
  simp only [eval, mul, Int.cast_add, Int.cast_mul]
  ring_nf
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  ring

/-- A complete integer sign test, written as a proposition for kernel reduction. -/
def Positive (x : Golden) : Prop :=
  let A := 2 * x.a + x.b
  (0 < A ∧ 0 ≤ x.b) ∨
  (0 ≤ A ∧ 0 < x.b) ∨
  (A < 0 ∧ 0 < x.b ∧ A * A < 5 * x.b * x.b) ∨
  (0 < A ∧ x.b < 0 ∧ 5 * x.b * x.b < A * A)

instance (x : Golden) : Decidable (Positive x) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def Nonnegative (x : Golden) : Prop := x = zero ∨ Positive x
instance (x : Golden) : Decidable (Nonnegative x) := inferInstanceAs (Decidable (_ ∨ _))

theorem positive_sound (x : Golden) (h : Positive x) : 0 < eval x := by
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : ((x.b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (x.b : ℝ)^2 := by
    rw [mul_pow, hs2]
    ring
  have he : 2 * eval x = (2 * (x.a : ℝ) + (x.b : ℝ)) + (x.b : ℝ) * Real.sqrt 5 := by
    simp only [eval, Real.goldenRatio]
    ring
  rcases h with h | h | h | h
  · have ha : 0 < 2 * (x.a : ℝ) + (x.b : ℝ) := by exact_mod_cast h.1
    have hb : 0 ≤ (x.b : ℝ) := by exact_mod_cast h.2
    have hp := mul_nonneg hb hs.le
    linarith
  · have ha : 0 ≤ 2 * (x.a : ℝ) + (x.b : ℝ) := by exact_mod_cast h.1
    have hb : 0 < (x.b : ℝ) := by exact_mod_cast h.2
    have hp := mul_pos hb hs
    linarith
  · have ha : 2 * (x.a : ℝ) + (x.b : ℝ) < 0 := by exact_mod_cast h.1
    have hb : 0 < (x.b : ℝ) := by exact_mod_cast h.2.1
    have hc : (2 * (x.a : ℝ) + (x.b : ℝ)) ^ 2 < 5 * (x.b : ℝ)^2 := by
      have hh : (2 * (x.a : ℝ) + (x.b : ℝ)) * (2 * (x.a : ℝ) + (x.b : ℝ)) <
          5 * (x.b : ℝ) * (x.b : ℝ) := by exact_mod_cast h.2.2
      nlinarith only [hh]
    have hp := mul_pos hb hs
    generalize (x.b : ℝ) * Real.sqrt 5 = y at he hsq hp
    nlinarith only [he, hsq, hp, hc, ha]
  · have ha : 0 < 2 * (x.a : ℝ) + (x.b : ℝ) := by exact_mod_cast h.1
    have hb : (x.b : ℝ) < 0 := by exact_mod_cast h.2.1
    have hc : 5 * (x.b : ℝ)^2 < (2 * (x.a : ℝ) + (x.b : ℝ)) ^ 2 := by
      have hh : 5 * (x.b : ℝ) * (x.b : ℝ) <
          (2 * (x.a : ℝ) + (x.b : ℝ)) * (2 * (x.a : ℝ) + (x.b : ℝ)) := by
        exact_mod_cast h.2.2
      nlinarith only [hh]
    have hp := mul_neg_of_neg_of_pos hb hs
    generalize (x.b : ℝ) * Real.sqrt 5 = y at he hsq hp
    nlinarith only [he, hsq, hp, hc, ha]

theorem nonnegative_sound (x : Golden) (h : Nonnegative x) : 0 ≤ eval x := by
  rcases h with rfl | h
  · simp
  · exact (positive_sound x h).le

end Golden

end PerkelCertificate
