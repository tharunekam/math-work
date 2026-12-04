module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Erdos120Research

/-- A window a full period plus a strip-width long contains one entire
prescribed phase strip. This is the backwards nesting step. -/
theorem contains_phase_strip {L R c δ θ : ℝ} (hc : 0 < c)
    (h : (1 + δ) / c ≤ R - L) :
    ∃ z : ℤ, L ≤ ((z : ℝ) + θ) / c ∧ ((z : ℝ) + θ + δ) / c ≤ R := by
  refine ⟨⌈L*c-θ⌉, ?_, ?_⟩
  · apply (le_div_iff₀ hc).2
    linarith [Int.le_ceil (L*c-θ)]
  · apply (div_le_iff₀ hc).2
    have hwidth := (div_le_iff₀ hc).1 h
    rw [sub_mul] at hwidth
    linarith [Int.ceil_lt_add_one (L*c-θ)]

end Erdos120Research

#print axioms Erdos120Research.contains_phase_strip
