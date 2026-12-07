module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-! A complex line can be stable under ordinary conjugation and project onto ℂ while
its Cartesian rational points consist only of the origin. -/

public section

namespace W863ComplexIrrationalGraph

open ComplexConjugate

noncomputable def line : Submodule ℂ (ℂ × ℂ) where
  carrier := {p | p.2 = (Real.sqrt 2 : ℂ) * p.1}
  zero_mem' := by
    change (0 : ℂ) = (Real.sqrt 2 : ℂ) * 0
    exact (mul_zero _).symm
  add_mem' := by
    intro x y hx hy
    change x.2 + y.2 = (Real.sqrt 2 : ℂ) * (x.1 + y.1)
    rw [mul_add, show x.2 = _ from hx, show y.2 = _ from hy]
  smul_mem' := by
    intro a x hx
    change a * x.2 = (Real.sqrt 2 : ℂ) * (a * x.1)
    rw [show x.2 = _ from hx, mul_left_comm]

theorem mem_line (z w : ℂ) : (z, w) ∈ line ↔ w = (Real.sqrt 2 : ℂ) * z := Iff.rfl

theorem projection_surjective (z : ℂ) : ∃ p : ℂ × ℂ, p ∈ line ∧ p.1 = z :=
  ⟨(z, (Real.sqrt 2 : ℂ) * z), (mem_line _ _).2 rfl, rfl⟩

theorem conjugate_mem_iff (z w : ℂ) : (conj z, conj w) ∈ line ↔ (z, w) ∈ line := by
  rw [mem_line, mem_line]
  have hc : conj ((Real.sqrt 2 : ℂ) * z) = (Real.sqrt 2 : ℂ) * conj z := by
    rw [map_mul, Complex.conj_ofReal]
  rw [← hc]
  exact (starRingEnd ℂ).injective.eq_iff

theorem rational_points (x y : ℚ) : ((x : ℂ), (y : ℂ)) ∈ line ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hr : (y : ℝ) = Real.sqrt 2 * (x : ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using (mem_line _ _).mp h
    have hx : x = 0 := by
      by_contra hne
      exact ((irrational_sqrt_two.mul_ratCast hne).ne_rat y) hr.symm
    subst x
    have hy : (y : ℝ) = 0 := by simpa only [Rat.cast_zero, mul_zero] using hr
    exact ⟨rfl, Rat.cast_eq_zero.mp hy⟩
  · rintro ⟨rfl, rfl⟩
    rw [mem_line, Rat.cast_zero, mul_zero]

theorem one_has_no_rational_lift : ¬ ∃ y : ℚ, ((1 : ℂ), (y : ℂ)) ∈ line := by
  rintro ⟨y, hy⟩
  have : (1 : ℚ) = 0 := ((rational_points 1 y).mp (by simpa only [Rat.cast_one] using hy)).1
  exact one_ne_zero this

end W863ComplexIrrationalGraph
