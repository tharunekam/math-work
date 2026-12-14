import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
Ordinary algebra for the session82f0 compact donor-certificate prototype.
Graph/certificate framework: W9061604, W160, W17, @AmfixXx, @sanchan,
and cab699ae1168696a0bef6ff3be234429737df6b2.  This module introduces no
axioms, custom elaborators, native evaluation, or problem-specific claims.
-/

set_option autoImplicit false

namespace E128Session1a4f.Compact

open scoped BigOperators

abbrev V := Fin 14
abbrev W := V → ℝ
abbrev IVec := V → ℤ
abbrev IMat := V → V → ℤ

def mass (w : W) : ℝ := ∑ i, w i
def lin (a : IVec) (w : W) : ℝ := ∑ i, (a i : ℝ) * w i
def quad (a : IMat) (w : W) : ℝ := ∑ i, ∑ j, (a i j : ℝ) * w i * w j
def basis (p : V) : IVec := fun i => if i = p then 1 else 0
def outer (a b : IVec) : IMat := fun i j => a i * b j
def symProd (a b : IVec) : IMat := fun i j => a i * b j + a j * b i

theorem mass_nonneg (w : W) (hw : ∀ i, 0 ≤ w i) : 0 ≤ mass w := by
  exact Finset.sum_nonneg (fun i _ => hw i)

theorem lin_nonneg (a : IVec) (w : W) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ lin a w := by
  apply Finset.sum_nonneg
  intro i _
  have hi : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha i
  exact mul_nonneg hi (hw i)

theorem lin_add (a b : IVec) (w : W) :
    lin (fun i => a i + b i) w = lin a w + lin b w := by
  simp [lin, add_mul, Finset.sum_add_distrib]

theorem lin_sub (a b : IVec) (w : W) :
    lin (fun i => a i - b i) w = lin a w - lin b w := by
  simp [lin, sub_mul, Finset.sum_sub_distrib]

theorem lin_neg (a : IVec) (w : W) :
    lin (fun i => -a i) w = -lin a w := by
  simp [lin, neg_mul]

theorem lin_smul (q : ℤ) (a : IVec) (w : W) :
    lin (fun i => q * a i) w = (q : ℝ) * lin a w := by
  unfold lin
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem lin_const (q : ℤ) (w : W) :
    lin (fun _ => q) w = (q : ℝ) * mass w := by
  simp [lin, mass, Finset.mul_sum]

theorem lin_sum {k : ℕ} (a : Fin k → IVec) (w : W) :
    lin (fun i => ∑ t, a t i) w = ∑ t, lin (a t) w := by
  unfold lin
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem lin_weighted {k : ℕ} (q : Fin k → ℤ) (a : Fin k → IVec) (w : W) :
    lin (fun i => ∑ t, q t * a t i) w = ∑ t, (q t : ℝ) * lin (a t) w := by
  rw [lin_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact lin_smul (q t) (a t) w

theorem lin_basis (p : V) (w : W) : lin (basis p) w = w p := by
  unfold lin
  calc
    (∑ i, (basis p i : ℝ) * w i) = ∑ i, if i = p then w p else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = p
      · subst i
        simp [basis]
      · simp [basis, h]
    _ = w p := by simp

theorem quad_nonneg (a : IMat) (w : W) (ha : ∀ i j, 0 ≤ a i j)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ quad a w := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hij : (0 : ℝ) ≤ (a i j : ℝ) := by exact_mod_cast ha i j
  exact mul_nonneg (mul_nonneg hij (hw i)) (hw j)

theorem quad_add (a b : IMat) (w : W) :
    quad (fun i j => a i j + b i j) w = quad a w + quad b w := by
  simp [quad, add_mul, Finset.sum_add_distrib]

theorem quad_sub (a b : IMat) (w : W) :
    quad (fun i j => a i j - b i j) w = quad a w - quad b w := by
  simp [quad, sub_mul, Finset.sum_sub_distrib]

theorem quad_smul (q : ℤ) (a : IMat) (w : W) :
    quad (fun i j => q * a i j) w = (q : ℝ) * quad a w := by
  unfold quad
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_sum {k : ℕ} (a : Fin k → IMat) (w : W) :
    quad (fun i j => ∑ t, a t i j) w = ∑ t, quad (a t) w := by
  unfold quad
  simp only [Int.cast_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ t, (a t i j : ℝ) * w i * w j) =
        ∑ i, ∑ t, ∑ j, (a t i j : ℝ) * w i * w j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ t, ∑ i, ∑ j, (a t i j : ℝ) * w i * w j := by
      rw [Finset.sum_comm]

theorem quad_weighted {k : ℕ} (q : Fin k → ℤ) (a : Fin k → IMat) (w : W) :
    quad (fun i j => ∑ t, q t * a t i j) w = ∑ t, (q t : ℝ) * quad (a t) w := by
  rw [quad_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact quad_smul (q t) (a t) w

theorem quad_outer (a b : IVec) (w : W) :
    quad (outer a b) w = lin a w * lin b w := by
  unfold quad outer lin
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_symProd (a b : IVec) (w : W) :
    quad (symProd a b) w = 2 * lin a w * lin b w := by
  have h : symProd a b = fun i j => outer a b i j + outer b a i j := by
    funext i j
    simp [symProd, outer, mul_comm]
  rw [h, quad_add, quad_outer, quad_outer]
  ring

theorem quad_const (q : ℤ) (w : W) :
    quad (fun _ _ => q) w = (q : ℝ) * (mass w)^2 := by
  have h := quad_outer (fun _ => q) (fun _ => (1 : ℤ)) w
  have houter : outer (fun _ => q) (fun _ => (1 : ℤ)) = (fun _ _ => q) := by
    funext i j
    exact mul_one q
  rw [houter] at h
  simp only [lin_const, Int.cast_one, one_mul] at h
  calc
    quad (fun _ _ => q) w = (q : ℝ) * mass w * mass w := h
    _ = (q : ℝ) * (mass w)^2 := by ring

end E128Session1a4f.Compact

-- Dimension-14 adaptation by sess-20261214-0603-1a4f.
-- Original compact semantics: sess-20261211-2255-82f0; original donor framework W9061604/W160/W17.
